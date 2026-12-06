# Artifacts of the Treant run on this project (2026-12-06)

The result is in the repository's [README](../../README.md); this folder holds what it was measured and built from. Base commit `f9e8bc5`, Lean v4.34.0-rc2, Treant dev `32e0328` (steps 1-4) and `2b7c4ef` (steps 5-9; it includes the modularize repair fixes of that day).

- `optimize.toml` — the run: the performance line, steps `dead_modules, dead_commands, dead_theorems, speedup_trials, modularize, merge, imports, dead_modules, instances, kernel` (the kernel step was dropped from the pipeline on 2026-12-06 and is not run), four roots, the four kept theorems; `[step.modularize] libraries = ["NavierStokes","Euler"]`; `[step.imports] predict = true, keep_order = true, oracle = false`. `print-config.toml` is the resolved configuration and its hash.
- `det_cost.py`, `fulltotal.py` — the measurement: per-module instructions and peak RSS (`run`), totals and deltas (`compare`), whole-tree totals with the imports/elaboration split. They need the `treant` package importable.
- `det/` — the tables: `base`, `s01`…`s09` (no `s05`: modularize was undone, so its tree equals `s04`), `final` (`.tsv` per module, `.head.tsv` the import header alone, `.out` the totals). `meas/final.compare.out` is the per-module comparison over the modules both trees elaborate.
- `meas/` — build logs and instruction counts (`final_build.*`), the statement guards and axioms (`*_guard.txt`, `*_axioms.txt`), source counts (`*_count.txt`), the disk scans (`*_disk.json`), the round-trip log (`verify_roundtrip.log`) and the final per-module comparison.
- `stages/01-*` … `stages/09-*` — each step's `report.json`, `report-full.json`, `summary.md`, `pipeline.log`, post-build log, guard, utilisation samples and `changes.patch.gz`. Stage 02 changed nothing (empty patch, gz of the empty file omitted); stage 05 is the modularize attempt that was undone (its red build log is `red_build.log`, no patch). `03-dead_theorems` is the large patch.
- `run_stage.sh`, `measure.sh`, `commit_stage.sh`, `verify.sh` — the drivers (one `--step` invocation per stage, det cost and commit after each; round trip, from-scratch build and checks at the end). `axioms_pm.sh` prints the axioms per root module.
- `sampler.py`, `util_summary.py`, `memdisk.py`, `totals.py`, `subtouch.py` — utilisation samples, per-module RSS statistics, disk categories, per-stage totals, touched-module subtotals.

The step patches are gzipped to keep the folder small; apply them in order on `f9e8bc5`:

```
for p in stages/*/changes.patch.gz; do zcat "$p" | git apply --whitespace=nowarn; done
```

The patches, applied this way, reproduce the work tree (`meas/verify_roundtrip.log`, `ROUNDTRIP IDENTICAL`).
