"""Per-stage det totals from det/sNN.out (falls back to s02=s01 when a step was a no-op)."""
import re, glob, json, os
def total(p):
    m = re.search(r"total ([0-9.]+)e\+(-?\d+)", open(p).read())
    return float(m.group(1)) * 10 ** int(m.group(2))
base = total("det/base.out")
prev = base
print("| # | step | det total | vs prev | vs base |")
for p in sorted(glob.glob("det/s[0-9][0-9].out")):
    n = p[5:7]
    t = total(p)
    print(f"| {n} | {t:.4e} | {100*(t-prev)/prev:+.3f}% | {100*(t-base)/base:+.3f}% |")
    prev = t
