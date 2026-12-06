"""Instructions over the modules a step's patch touched: subtouch.py PREV.tsv CUR.tsv PATCH [BASE.tsv]
Prints the touched-module subtotal in both trees, the whole-tree common total, and (with BASE) the
touched modules' base cost. Module names come from the patch's file paths; deleted modules are listed."""
import sys, csv, re
EX = {"Euler.PacketJoinedResidualFields", "Euler.PacketResidualTailActual", "Euler.PacketSourceResidualFields"}
def load(p):
    return {r[0]: float(r[2] or 0) for r in csv.reader(open(p), delimiter='\t') if r and r[0] != 'module' and (len(r) < 5 or r[4] == '0') and r[0] not in EX}
def mods(patch):
    s = set()
    for line in open(patch, errors='replace'):
        m = re.match(r'^(?:---|\+\+\+) [ab]/(.+)$', line.rstrip('\n'))
        if not m: continue
        f = m.group(1)
        if f.endswith('.lean'):
            s.add(f[:-5].replace('/', '.'))
    return s
def si(x): return f"{x/1e12:.2f}T"
prev, cur = load(sys.argv[1]), load(sys.argv[2])
t = mods(sys.argv[3]); base = load(sys.argv[4]) if len(sys.argv) > 4 else None
common = set(prev) & set(cur) - EX
touched = sorted(t & set(prev) & set(cur))
gone = sorted(t & set(prev) - set(cur)); new = sorted(t & set(cur) - set(prev))
sp, sc = sum(prev[m] for m in touched), sum(cur[m] for m in touched)
tp, tc = sum(prev[m] for m in common), sum(cur[m] for m in common)
print(f"touched modules (in both trees): {len(touched)}, previous {si(sp)}, now {si(sc)} ({100*(sc-sp)/sp:+.2f}%)")
if base:
    sb = sum(base.get(m, 0) for m in touched)
    print(f"touched modules at base: {si(sb)}; vs now {100*(sc-sb)/sb:+.2f}%")
print(f"whole tree, common modules: previous {si(tp)}, now {si(tc)} ({100*(tc-tp)/tp:+.2f}%)")
print(f"deleted modules: {len(gone)}, previous cost {si(sum(prev[m] for m in gone))}")
print(f"new modules: {len(new)}")
