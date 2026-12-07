# Treant performance run: how this tree was optimized

> Treant is an optimizer for Lean projects. This fork holds its result on this project, one stage per branch (`treant/01`…`treant/09`), starting from `f9e8bc5`. Every number is instructions retired by Lean's own elaboration, measured module by module, so it does not depend on machine load.

## Result

**The optimized tree needs 25.00% fewer instructions and 44.0% less aggregated RSS to elaborate than `f9e8bc5`, with the same root statements and base axioms.**

| tree | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| **final (`treant/09-instances`)** | **50.33T (−25.00%)** | **2.08 GiB (−44.1%)** | **3.99 GiB (−42.5%)** | **6.50 GiB (−7.4%)** | **7.54 GB (−21.2%)** |

Import loading falls 16.86T → 13.46T (−20.2%) and elaboration 50.25T → 36.87T (−26.6%). Peak RSS is the largest peak resident set of a single module, averaged over the modules the two trees share; aggregated RSS is the sum of every module's peak, each compiled alone. Modularize moves both together: a `module` file no longer loads its library's aggregate header (mean 3.70 → 2.08 GiB, p99 6.86 → 3.99 GiB, aggregate 9,504 → 5,351 GiB).

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile options) against the tree's own compiled files, under `perf stat -e instructions:u`; peak RSS is that run's kernel-reported maximum (`wait4`), and the aggregated figure sums it over modules. Repeat runs agree within ±0.02%. Three Euler modules failed under synchronous elaboration in the base tree (`PacketJoinedResidualFields`, `PacketResidualTailActual`, `PacketSourceResidualFields`); they elaborate after the dead-code stages and are excluded from every total for like-for-like comparison. The from-scratch build of the final tree is green in 11,336 jobs, 56.48T instructions:u and 407 s at 256 threads (the base tree's from-scratch build measured 72.68T and 605 s at 128 threads in the earlier run on the same commit and toolchain).

## What was optimized

Nine operations ran; `kernel` is not in the pipeline any more. Instructions are the operation's share of the whole-project cost.

| operation | what it does | edits | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|---|---|
| dead_modules | deletes modules no root reaches | 74 modules, 26,013 lines | 64.48T (−3.91%) | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB (0.0%) |
| dead_commands | deletes inert commands (`#check`, `example`, …) | none outside the roots | 64.49T (+0.00%) | 3.73 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB (0.0%) |
| dead_theorems | deletes theorems and defs nothing kept reaches | 11,253 in 1,413 files | 55.31T (−14.24%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB (−3.0%) |
| speedup_trials | drops `simp` arguments that do not change the goal, `simpa` → term, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper | 2,202 edits in 752 files | 53.60T (−3.09%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB (−3.0%) |
| modularize | turns `NavierStokes` and `Euler` into `module` files, each listing the imports it uses | 2,581 files, 2 repair edits | 50.50T (−5.78%) | 2.08 GiB | 3.99 GiB | 6.50 GiB | 7.49 GB (−21.7%) |
| merge | folds thin wrapper modules into what they wrap | 13 wrappers, 64 files | 50.43T (−0.13%) | 2.08 GiB | 3.99 GiB | 6.50 GiB | 7.50 GB (−21.6%) |
| imports | gives each file the exact set of imported modules it uses | 2,808 edits in 141 files (2,401 reverted) | 50.42T (−0.02%) | 2.08 GiB | 3.98 GiB | 6.50 GiB | 7.50 GB (−21.6%) |
| dead_modules (second pass) | deletes what the import edits orphaned | 0 of 2,572 modules | 50.42T (+0.00%) | 2.08 GiB | 3.98 GiB | 6.50 GiB | 7.50 GB (−21.6%) |
| instances | adds shortcut instances for slow, repeated typeclass searches | 11 shortcuts in 11 modules (every module traced) | 50.33T (−0.19%) | 2.08 GiB | 3.99 GiB | 6.50 GiB | 7.54 GB (−21.2%) |
| **whole tree, after stage 09** |  |  | **50.33T (−25.00%)** | **2.08 GiB (−44.1%)** | **3.99 GiB (−42.5%)** | **6.50 GiB (−7.4%)** | **7.54 GB (−21.2%)** |

The dominant operation is `dead_theorems` (−14.24%), then `modularize` (−5.78%), `dead_modules` (−3.91%) and `speedup_trials` (−3.09%). Peak and aggregated RSS are the stage's tables over the modules common with base; build disk is the tree's own build artifacts (at the final tree: `.setup.json` 6.19 GB, `.olean` 1.16 GB, `.ilean` 0.10 GB, `.ir` 0.07 GB), measured on the built stage trees. Every number is instructions retired measured module by module, so it does not depend on machine load.

**`modularize` is applied.** 2,581 files became `module` files, two repair edits in one file, and the build gate took 5 builds. Import loading falls 16.25T → 13.52T (−16.82%) and elaboration 37.35T → 36.98T (−0.98%), for a net −5.78%; mean per-module peak RSS falls 3.70 → 2.08 GiB and the aggregate 9,504 → 5,351 GiB. A file whose `variable` embeds a proof is emitted once and shared (`set_option backward.proofsInPublic true`) rather than copied into every module importing it; before that fix three such files were copied into 237 modules each, which cost 4.8 percentage points of elaboration for declarations no consumer used. Branch `treant/05-modularize` carries the converted tree.

**Stages 06–09 were re-run on top of the applied modularize.** Merge folds 13 import-only wrappers (they exist again on a module tree), imports narrows 2,808 clauses in 141 files of which 407 survive — nearly a no-op, because modularize already wrote each file's exact imports — the second dead_modules pass finds nothing, and instances traces every module and accepts 11 shortcuts. Together they are worth −0.46%; the final tree is 50.33T against 67.11T, −25.00%.

## Per module

2,568 modules are common to both trees; 2,397 got cheaper and 171 more expensive, +0.164T instructions in total.

| module | base | final | change |
|---|---|---|---|
| `Euler.EulerProof` | 1,726.7G | 1,205.1G | −30.2% |
| `NavierStokes.ActualReferenceRebase` | 314.2G | 80.0G | −74.5% |
| `NavierStokes.ShapedWaitBounds` | 194.8G | 36.1G | −81.5% |
| `NavierStokes.CorrectionStep` | 288.2G | 145.6G | −49.5% |
| `NavierStokes.ActivationCone` | 203.5G | 63.0G | −69.1% |
| `NavierStokes.BasePhaseGeometry` | 163.7G | 61.9G | −62.2% |

| module | base | final | change |
|---|---|---|---|
| `NavierStokes.RadialAlias` | 12.9G | 59.3G | +357.8% |
| `NavierStokes.AxisProfile` | 14.0G | 50.0G | +258.2% |
| `NavierStokes.ClosedIntervalCk` | 20.9G | 44.8G | +114.7% |
| `NavierStokes.DiophantineGraph` | 13.2G | 26.2G | +98.1% |

The rises are modules whose imports changed shape after the dead-code and merge stages; each still compiles in the same time order of magnitude, and the tree-wide total falls throughout.

## Verification

- **Round trip.** The stage patches, applied in order to a fresh clone of `f9e8bc5`, reproduce the work tree byte for byte (`ROUNDTRIP IDENTICAL`).
- **From-scratch build.** Green, 11,336 jobs, 0 errors; 56.48T instructions:u, 407 s at 256 threads.
- **Statement guard.** The four comparator theorems' statements are byte-equal to base: `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic`, `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity`.
- **Axioms.** `[propext, Classical.choice, Quot.sound]`, unchanged; `sorryAx` only in the two challenge modules, by design.
- **`sorry`.** Four warnings, all in `ComparatorChallenges/` (`Euler.lean` 197, 282; `NavierStokes.lean` 384, 391), exactly as in base.
- **Size.** 2,659 → 2,571 files, 641,332 → 478,668 lines, 33.72 → 24.47 MB, 51,018 → 37,524 declarations, 38,554 → 27,028 theorems.

## Reproduce

The experiment artifacts (configs, per-step patches and reports, det tables, build/guard/axiom records, scripts) are in [`experiments/treant-perf/`](experiments/treant-perf/). Apply the patches in order on `f9e8bc5`:

```
for p in experiments/treant-perf/stages/*/changes.patch.gz; do zcat "$p" | git apply --whitespace=nowarn; done
```

Measure with `experiments/treant-perf/det_cost.py run <tree> <prefix> -w <cores>` and compare with `compare <base prefix> <prefix>`; the whole-tree split is `fulltotal.py`.

## Per-stage detail

Branches `treant/baseline` (an empty marker on `f9e8bc5`) and `treant/01`…`treant/09`, each with its own README: what it changed, its counts, its effect and the diff to its predecessor. `treant/05-modularize` carries the converted tree; there is no kernel branch.

The project's original README is [here](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
