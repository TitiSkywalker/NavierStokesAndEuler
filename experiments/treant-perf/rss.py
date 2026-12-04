"""Per-module peak RSS stats from a det_cost .tsv (col 6, KiB)."""
import sys, statistics
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
v = sorted((int(r[5]), r[0]) for r in rows if len(r) > 5 and r[5] not in ("", "None")) if False else []
for r in rows:
    if len(r) > 5 and r[5].strip() not in ("", "None"):
        v.append((int(r[5]), r[0]))
v.sort()
n = len(v)
def pct(p):
    return v[max(0, (p*n + 99)//100 - 1)][0]
print(f"n={n} max={v[-1][0]/1048576:.2f}G p50={pct(50)/1048576:.2f}G p99={pct(99)/1048576:.2f}G sum={sum(x[0] for x in v)/1048576:.1f}G")
print("top10:")
for kb, m in v[-10:][::-1]:
    print(f"  {kb/1048576:.2f}G  {m}")
