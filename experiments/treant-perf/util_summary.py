"""Per-step utilisation from util_pipeline.tsv: wall (samples*30s), mean/max pipeline cores,
core-hours used, and idle core-hours vs the 128-core cap."""
import sys, collections
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1] if len(sys.argv) > 1 else "util_pipeline.tsv")][1:]
by = collections.OrderedDict()
for t, step, cores, busy, n, load in rows:
    by.setdefault(step, []).append(float(cores))
print("| step | wall (min, sampled) | mean cores | max cores | core-h used | idle core-h vs 256 |")
print("|---|---|---|---|---|---|")
for s, v in by.items():
    w = len(v) * 30
    print(f"| {s} | {w/60:.0f} | {sum(v)/len(v):.1f} | {max(v):.0f} | {sum(v)*30/3600:.1f} | {(256*len(v)-sum(v))*30/3600:.1f} |")
