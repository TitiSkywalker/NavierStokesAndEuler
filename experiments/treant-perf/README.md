# Artifacts of the Treant run on this project (2026-12-03/04)

The result is in the repository's [README](../../README.md); this folder holds what it was measured and built from. Base commit `f9e8bc5`, Lean v4.34.0-rc2, Treant dev `047a613` (steps 1–7) and `21f3ece` (the imports predict pre-pass and steps 8–10).

- `optimize.toml` — the run: the performance line, all ten steps, four roots, the four kept theorems. `optimize-imports.toml` adds `predict = true` for the imports stage.
- `det_cost.py`, `fulltotal.py` — the measurement: per-module instructions and peak RSS (`run`), totals and deltas (`compare`), whole-tree totals with the imports/elaboration split. They need the `treant` package importable.
- `det/` — the tables: `base`, `s01`…`s10`, `final` (`.tsv` per module, `.head.tsv` the import header alone, `.out` the totals). `final.compare.out` is the per-module comparison over the modules both trees elaborate.
- `meas/` — build logs and instruction counts (`*_build.*`), statement guards and axioms (`*_guard.txt`, `*_axioms.txt`), source counts (`*_count.txt`), the disk scans (`*_disk.json`) and the round-trip log (`verify.log`).
- `stages/01-*` … `stages/10-*` — each step's `report.json` (counts, builds, edit classes), `report-full.json`, `summary.md`, `pipeline.log`, post-build log, guard, utilisation samples and `changes.patch.gz`. `05-modularize` is the attempt that failed and was undone; it has no patch.
- `run_pipeline.sh`, `stage.sh`, `start.sh`, `finish.sh`, `commit_stage.sh` — the drivers (one `--step` invocation per stage, det cost and commit after each). `verify.sh` replays the patches, rebuilds from scratch and checks guard, axioms and `sorry`. `axioms_pm.sh` prints the axioms per root module.
- `sampler.py`, `util_summary.py`, `rss.py`, `memdisk.py`, `stages.py` — utilisation samples, per-module RSS statistics, disk categories, per-stage totals.

The step patches are gzipped to keep the folder small; apply them in order on `f9e8bc5`:

```
for p in stages/*/changes.patch.gz; do zcat "$p" | git apply --whitespace=nowarn; done
```

The patches, applied this way, reproduce the work tree (`meas/verify.log`, `ROUNDTRIP IDENTICAL`).
