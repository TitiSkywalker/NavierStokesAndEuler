"""Per-stage whole-tree det totals in SI units from det/sNN.out (+ .head.out), with deltas.

Usage: totals.py [det dir] [--markdown]
Reads base.out and s01.out ... and prints one row per prefix: modules, total, imports, elaboration,
delta vs the previous prefix and vs base. SI units: 67.11T, never 1e13.
"""
import re, sys, glob, os

def total(p):
    s = open(p).read()
    m = re.search(r"total ([0-9.]+)e\+(-?\d+)", s)
    return float(m.group(1)) * 10 ** int(m.group(2))
def modules(p):
    m = re.search(r"(\d+) modules, total", open(p).read())
    return int(m.group(1))
def si(x):
    for u, s in ((1e12, "T"), (1e9, "G"), (1e6, "M")):
        if abs(x) >= u:
            return f"{x/u:.2f}{s}"
    return f"{x:.0f}"
def main():
    d = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else "."
    md = "--markdown" in sys.argv
    pre = os.path.join(d, "base")
    rows = [("base", pre)]
    for p in sorted(glob.glob(os.path.join(d, "s[0-9][0-9].out"))):
        rows.append((os.path.basename(p)[:-4], p[:-4]))
    b, bi, be = total(pre + ".out"), total(pre + ".head.out"), None
    be = b - bi
    prev, pi = b, bi
    if md:
        print("| tree | modules | instructions | imports | elaboration | vs prev | vs base |")
        print("|---|---|---|---|---|---|---|")
    for name, p in rows:
        t, h = total(p + ".out"), total(p + ".head.out")
        n = modules(p + ".out")
        if name == "base":
            print(f"| base | {n} | {si(t)} | {si(h)} | {si(t-h)} | — | — |") if md else print(f"base: {n} modules total={si(t)} imports={si(h)} elab={si(t-h)}")
        else:
            line = f"| {name} | {n} | {si(t)} | {si(h)} | {si(t-h)} | {100*(t-prev)/prev:+.2f}% | {100*(t-b)/b:+.2f}% |"
            print(line) if md else print(f"{name}: {n} modules total={si(t)} ({100*(t-prev)/prev:+.3f}%) imports={si(h)} ({100*(h-pi)/pi:+.3f}%) elab={si(t-h)} ({100*((t-h)-(prev-pi))/(prev-pi):+.3f}%) vs base {100*(t-b)/b:+.3f}%")
        prev, pi = t, h
main()
