"""Disk and per-module artifact sizes of a built tree: scan_disk + category totals (JSON)."""
import json, sys
sys.path.insert(0, "/data/liguchan/Lean/Treant")
from treant.profile.build.resources import scan_disk, category, CATEGORIES
tree = sys.argv[1]
mods, disk = scan_disk(tree)
cats = {c: 0 for c in CATEGORIES}
for suffix, n in disk.own.items():
    cats[category(suffix)] += n
out = {"tree": tree, "own_by_suffix": disk.own, "own_by_category": cats,
       "own_total": sum(cats.values()), "unattributed": disk.unattributed,
       "packages": disk.packages, "modules": len(mods)}
print(json.dumps(out, indent=1, sort_keys=True))
