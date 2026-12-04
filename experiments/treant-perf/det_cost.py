"""Deterministic compile cost of a built Lake project: every module of its libraries re-elaborated
once, synchronously, against the tree's own oleans, counted in instructions retired.

Full-build instruction counts vary by a few percent (threads waiting on locks spin in user space).
This doesn't: each module runs as ``lean -j1 -DElab.async=false <leanOptions> <moreLeanArgs> <file>``
(options of the module's library, as Lake passes them) under ``perf stat -e instructions:u``; repeat
runs agree to ±0.02% in total.  Run it on a quiet machine, on a tree that is already built (it
builds nothing and writes nothing in the tree).

    python -m scripts.det_cost run <tree> <prefix> [-w N] [--lib L]... [--modules FILE] [--header-only]
    python -m scripts.det_cost compare <base prefix> <prefix>... [--top K]

``run`` writes ``<prefix>.tsv``: module, file, instructions, seconds, rc, peak RSS in KiB (one row
per module, by name; the RSS is ``ru_maxrss`` from ``wait4`` on ``perf``, which covers its ``lean``
child: the module's single-thread memory peak, free to measure), and prints the total over the modules that elaborate.  A module that fails under sync
elaboration (rc != 0; RH's ``Lib.Cohomology.LerayHirsch`` is one) is listed and left out of every
total.  ``--header-only`` runs only each file's import header (its ``module``/``import`` lines):
the cost of loading its imports; write it to ``<prefix>.head`` next to the full run, so
``compare`` splits the total into imports and elaboration (full - header).

``compare`` prints, for each prefix, the total (and imports/elaboration when both ``.head.tsv``
exist) over the modules every tree has and elaborates, with deltas against the first, then the
``--top`` modules whose instructions changed most.  When every ``.tsv`` has the RSS column it
also prints the per-module peak RSS (max, p50, p99, sum) over the same modules.  Layout, libraries and options come from the
lakefile (:class:`treant.project.lake.LakeConfig`, :func:`treant.profile.sources.lean_options`).
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from treant.profile.sources import as_flags, lean_options
from treant.project.lake import LakeConfig, _load

#: an import-header line (``module``, ``prelude``, ``[public|private|meta] import``)
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s|^module\b|^prelude\b")


def more_lean_args(data: dict, library: str) -> List[str]:
    """``moreLeanArgs`` of the package, then of ``library`` (the lakefile as a dict)."""
    lib = next((t for t in data.get("lean_lib", []) if t.get("name") == library), {})
    return [str(a) for a in data.get("moreLeanArgs", [])] + [str(a) for a in lib.get("moreLeanArgs", [])]


def modules(tree: Path, libraries: Sequence[str] = ()) -> List[Tuple[str, str, List[str]]]:
    """``(module, file, lean args)`` for every module of ``libraries`` (default: all), the file
    project-relative.  A module is the library's that selects it (its roots or globs)."""
    lake, data = LakeConfig.read(tree), _load(tree)
    libs = [t for t in lake.libraries if not libraries or t.name in libraries]
    missing = set(libraries) - {t.name for t in libs}
    if missing:
        raise SystemExit(f"no lean_lib {sorted(missing)} in {tree} (has {[t.name for t in lake.libraries]})")
    layout, out = lake.layout, {}
    args = {t.name: as_flags(lean_options(tree, t.name)) + more_lean_args(data, t.name) for t in libs}
    top = str(tree)
    for d, dirs, files in os.walk(top):  # once, not per library: FLT has 60k files at its root
        dirs[:] = sorted(x for x in dirs if x not in (".lake", ".git"))
        rel_dir = os.path.relpath(d, top)
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            rel = name if rel_dir == "." else f"{rel_dir}/{name}"
            src, m = layout.source_dir_of(rel), layout.module_of(rel)
            t = next((t for t in libs if t.src_dir == src and t.selects(m)), None)
            if t is not None:
                out.setdefault(m, (m, rel, args[t.name]))
    return sorted(out.values())


def header(text: str) -> str:
    """The import header of ``text``: leading comments and blank lines blanked, the
    ``module``/``import`` lines kept, everything from the first other line dropped."""
    head = []
    for line in text.split("\n"):
        if IMPORT.match(line):
            head.append(line)
        elif not line.strip() or line.lstrip().startswith("--") or line.startswith("/-"):
            head.append("")
        else:
            break
    return "\n".join(head) + "\n"


def measure(tree: Path, rows: List[Tuple[str, str, List[str]]], workers: int,
            header_only: bool = False) -> List[Tuple[str, str, int, float, int, int]]:
    """``(module, file, instructions, seconds, rc, peak RSS KiB)`` per row, ``workers`` at a time,
    largest first."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    p = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=tree, capture_output=True, text=True, env=env)
    if p.returncode != 0:
        raise SystemExit(f"`lake env` failed in {tree}: {p.stderr.strip()[-300:]}")
    env["LEAN_PATH"] = p.stdout.strip()
    tmp = Path(tempfile.mkdtemp(prefix="det-cost-"))

    def one(i_row):
        i, (module, rel, args) = i_row
        perf, src = tmp / f"{i}.perf", rel
        if header_only:
            src = str(tmp / f"{i}.lean")
            Path(src).write_text(header((tree / rel).read_text(encoding="utf-8")))
        start = time.monotonic()
        p = subprocess.Popen(["perf", "stat", "-e", "instructions:u", "-x,", "-o", str(perf),
                              "lean", "-j1", "-DElab.async=false", *args, src],
                             cwd=tree, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        dt = time.monotonic() - start
        n = next((int(line.split(",")[0]) for line in perf.read_text().splitlines()
                  if "instructions" in line and line.split(",")[0].isdigit()), 0)
        return module, rel, n, dt, p.returncode, usage.ru_maxrss

    order = sorted(enumerate(rows), key=lambda r: -(tree / r[1][1]).stat().st_size)
    try:
        with ThreadPoolExecutor(max(1, workers)) as pool:
            return sorted(pool.map(one, order))
    finally:
        for f in tmp.iterdir():
            f.unlink()
        tmp.rmdir()


def load(prefix: str) -> Dict[str, Tuple[int, int]]:
    """``{module: (instructions, rc)}`` from ``<prefix>.tsv``."""
    out = {}
    for line in Path(prefix + ".tsv").read_text().splitlines():
        c = line.split("\t")
        if len(c) >= 5 and not line.startswith("#"):
            out[c[0]] = (int(c[2]), int(c[4]))
    return out


def load_rss(prefix: str) -> Optional[Dict[str, int]]:
    """``{module: peak RSS KiB}`` from ``<prefix>.tsv``, or None if a row has no RSS column (older runs)."""
    out = {}
    for line in Path(prefix + ".tsv").read_text().splitlines():
        c = line.split("\t")
        if len(c) >= 5 and not line.startswith("#"):
            if len(c) < 6:
                return None
            out[c[0]] = int(c[5])
    return out


def percentile(values: Sequence[int], p: int) -> int:
    """Nearest-rank ``p``-th percentile of ``values`` (0 if empty)."""
    ordered = sorted(values)
    return ordered[max(0, (p * len(ordered) + 99) // 100 - 1)] if ordered else 0


def compare(prefixes: Sequence[str], top: int = 10) -> str:
    full = {p: load(p) for p in prefixes}
    heads = {p: load(p + ".head") for p in prefixes if Path(p + ".head.tsv").is_file()}
    split = len(heads) == len(prefixes)
    common = set.intersection(*(set(f) for f in full.values()))
    failed = sorted(m for m in common if any(full[p][m][1] != 0 for p in prefixes))
    if split:
        common &= set.intersection(*(set(h) for h in heads.values()))
    common -= set(failed)
    lines = [f"{len(common)} modules in common" + (f"; excluded (fail under sync elaboration): {', '.join(failed)}"
                                                    if failed else "")]
    total = lambda d: sum(d[m][0] for m in common)  # noqa: E731
    pct = lambda a, b: f"{(a - b) / b * 100:+.2f}%" if b else "n/a"  # noqa: E731
    base = prefixes[0]
    b_full = total(full[base])
    b_head = total(heads[base]) if split else 0
    for p in prefixes:
        f = total(full[p])
        line = f"{p}: modules={len(full[p])} total={f:.4e} ({pct(f, b_full)})"
        if split:
            h = total(heads[p])
            line += f" imports={h:.4e} ({pct(h, b_head)}) elab={f - h:.4e} ({pct(f - h, b_full - b_head)})"
        lines.append(line)
    rss = {p: load_rss(p) for p in prefixes}
    if all(r is not None for r in rss.values()):
        gib = lambda kb: f"{kb / 2**20:.2f} GiB"  # noqa: E731
        lines.append("per-module peak RSS (single-thread, wait4 ru_maxrss) over the same modules:")
        b_sum = sum(rss[base][m] for m in common)
        for p in prefixes:
            v = [rss[p][m] for m in common]
            largest = max(common, key=lambda m: (rss[p][m], m)) if common else "-"
            lines.append(f"  {p}: max={gib(max(v, default=0))} ({largest}) p50={gib(percentile(v, 50))} "
                         f"p99={gib(percentile(v, 99))} sum={gib(sum(v))} ({pct(sum(v), b_sum)})")
    for p in prefixes[1:]:
        delta = sorted(((full[p][m][0] - full[base][m][0], m) for m in common), key=lambda d: -abs(d[0]))[:top]
        if delta:
            lines.append(f"top {len(delta)} changed modules, {p} vs {base}:")
            lines += [f"  {d:+.4e} ({pct(full[p][m][0], full[base][m][0])})  {m}" for d, m in delta]
    only = {p: sorted(set(full[p]) - set.intersection(*(set(f) for f in full.values()))) for p in prefixes}
    for p, ms in only.items():
        if ms:
            lines.append(f"only in {p}: {len(ms)} modules ({', '.join(ms[:5])}{', ...' if len(ms) > 5 else ''})")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="measure a built tree")
    r.add_argument("tree", type=Path)
    r.add_argument("prefix")
    r.add_argument("-w", "--workers", type=int, default=os.cpu_count() or 1, help="lean processes at once (default: every core)")
    r.add_argument("--lib", action="append", default=[], help="a lean_lib to measure (repeat; default: all)")
    r.add_argument("--modules", type=Path, help="only these modules (a file, one per line; e.g. a cone)")
    r.add_argument("--header-only", action="store_true", help="only each file's import header")
    c = sub.add_parser("compare", help="totals and deltas over the common modules")
    c.add_argument("prefixes", nargs="+")
    c.add_argument("--top", type=int, default=10)
    a = ap.parse_args(argv)
    if a.cmd == "compare":
        print(compare(a.prefixes, a.top))
        return
    tree = a.tree.resolve()
    rows = modules(tree, a.lib)
    if a.modules:
        wanted = set(a.modules.read_text().split())
        missing = wanted - {m for m, _, _ in rows}
        if missing:
            raise SystemExit(f"{len(missing)} modules not in the libraries: {', '.join(sorted(missing)[:5])}")
        rows = [r for r in rows if r[0] in wanted]
    if not rows:
        raise SystemExit(f"no modules in {tree} ({a.lib or 'every library'})")
    found = measure(tree, rows, a.workers, a.header_only)
    Path(a.prefix + ".tsv").parent.mkdir(parents=True, exist_ok=True)
    with open(a.prefix + ".tsv", "w") as out:
        for m, f, n, dt, rc, kb in found:
            out.write(f"{m}\t{f}\t{n}\t{dt:.2f}\t{rc}\t{kb}\n")
    bad = [m for m, _, _, _, rc, _ in found if rc != 0]
    ok = sum(n for _, _, n, _, rc, _ in found if rc == 0)
    print(f"{tree}: {len(found)} modules, total {ok:.4e} instructions:u over {len(found) - len(bad)}; "
          f"{len(bad)} failed under sync elaboration (excluded): {', '.join(bad) or '-'}")


if __name__ == "__main__":
    sys.exit(main())
