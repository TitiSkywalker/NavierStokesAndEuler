"""Full-tree det_cost totals (every module that elaborates, the three sync-elaboration failures excluded everywhere) and deltas vs the first prefix."""
import csv, sys
EXCLUDED = {"Euler.PacketJoinedResidualFields", "Euler.PacketResidualTailActual", "Euler.PacketSourceResidualFields"}
def load(p):
    return {r[0]: (float(r[2] or 0), r[4]) for r in csv.reader(open(p), delimiter='\t') if r[0] != 'module'}
def tot(d): return sum(v for m, (v, rc) in d.items() if rc == '0' and m not in EXCLUDED)
base = None
for pre in sys.argv[1:]:
    f, h = load(pre + '.tsv'), None
    try: h = load(pre + '.head.tsv')
    except OSError: pass
    t = tot(f); ht = tot(h) if h else float('nan'); e = t - ht
    if base is None: base = (t, ht, e)
    print(f"{pre}: modules={len(f)} total={t:.4e} ({(t/base[0]-1)*100:+.2f}%) imports={ht:.4e} ({(ht/base[1]-1)*100:+.2f}%) elab={e:.4e} ({(e/base[2]-1)*100:+.2f}%)")
