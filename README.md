# Treant performance run: how this tree was optimized

> Treant is an optimizer for Lean projects. This fork holds its result on this project, one stage per branch (`treant/01`…`treant/09`), starting from `f9e8bc5`. Every number is instructions retired by Lean's own elaboration, measured module by module, so it does not depend on machine load.

## Result

**The optimized tree needs 22.14% fewer instructions and 44.5% less aggregated RSS to elaborate than `f9e8bc5`, with the same root statements and base axioms.**

| tree | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| **final (`treant/09-instances`)** | **52.25T (−22.14%)** | **2.05 GiB (−44.6%)** | **3.98 GiB (−41.4%)** | **4.26 GiB (−38.3%)** | — |

Import loading falls 16.84T → 13.32T (−20.9%) and elaboration 50.27T → 38.93T (−22.6%). Peak RSS is the largest peak resident set of a single module; aggregated RSS is the sum of every module's peak, each compiled alone, over the 2,585 modules present in both trees. Modularize moves both together: imports fall 16.8% and every module's resident set with them, because a `module` file no longer loads its library's aggregate header (p99 6.94 → 3.98 GiB, aggregate 9,557 → 5,300 GiB).

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile options) against the tree's own compiled files, under `perf stat -e instructions:u`; peak RSS is that run's kernel-reported maximum (`wait4`), and the aggregated figure sums it over modules. Repeat runs agree within ±0.02%. Three Euler modules failed under synchronous elaboration in the base tree (`PacketJoinedResidualFields`, `PacketResidualTailActual`, `PacketSourceResidualFields`); they elaborate after the dead-code stages and are excluded from every total for like-for-like comparison. The from-scratch build of the final tree is green in 11,336 jobs, 56.48T instructions:u and 407 s at 256 threads (the base tree's from-scratch build measured 72.68T and 605 s at 128 threads in the earlier run on the same commit and toolchain).

## What was optimized

Nine operations ran; `kernel` is not in the pipeline any more. Instructions are the operation's share of the whole-project cost.

| operation | what it does | edits | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|---|---|
| dead_modules | deletes modules no root reaches | 74 modules, 26,013 lines | 64.48T (−3.91%) | — | — | 7.02 GiB (0.0%) | — |
| dead_commands | deletes inert commands (`#check`, `example`, …) | none outside the roots | 64.49T (+0.005%) | — | — | 7.02 GiB (0.0%) | — |
| dead_theorems | deletes theorems and defs nothing kept reaches | 11,253 in 1,413 files | 55.28T (−14.27%) | — | — | 6.91 GiB (−1.6%) | — |
| speedup_trials | drops `simp` arguments that do not change the goal, `simpa` → term, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper | 2,202 edits in 752 files | 53.57T (−3.09%) | — | — | 6.91 GiB (−1.6%) | — |
| modularize | turns `NavierStokes` and `Euler` into `module` files, each listing the imports it uses | 2,583 files, 1 repaired | 52.68T (−1.72%) | 2.07 GiB (−43.9%) | 3.96 GiB (−41.7%) | 6.47 GiB (−6.4%) | — |
| merge | folds thin wrapper modules into what they wrap | 0 of 0 planned (none exist on a module tree) | 52.68T (0) | — | — | 6.47 GiB (0.0%) | — |
| imports | gives each file the exact set of imported modules it uses | 36,216 edits in 1,831 files (733 reverted) | stages 06–09 measured together | — | — | — | — |
| dead_modules (second pass) | deletes what the import edits orphaned | 0 of 2,585 modules | 0 | — | — | — | — |
| instances | adds shortcut instances for slow, repeated typeclass searches | 2 shortcuts in 2 files | joint **−0.82%** for stages 06–09 (52.68T → 52.25T) | 2.05 GiB (−44.6%) | 3.98 GiB (−41.4%) | 4.26 GiB (−38.3%) | — |
| kernel | not run: the method is out of the pipeline (its remaining class is structurally unfixable; see Treant's `docs/methods/kernel.md`) | — | — | — | — | — | — |
| **whole tree, after stage 09** |  |  | **52.25T (−22.14%)** | **2.05 GiB (−44.6%)** | **3.98 GiB (−41.4%)** | **4.26 GiB (−38.3%)** | — |

The dominant operation is `dead_theorems` (−14.27%), then `dead_modules` (−3.91%) and `speedup_trials` (−3.09%). Peak and aggregated RSS are the stage's tables over the modules common with base; build disk was measured on the pre-modularize trees only (base 9.57 GB → 8.46 GB) and has not been re-measured for the modularized tree, whose per-file import lists make it larger in source lines.

**`modularize` is applied.** 2,583 files became `module` files, one file needed a repair edit, and the build gate took 5 builds. Import loading falls 16.25T → 13.52T (−16.80%) and elaboration rises 37.35T → 39.16T (+4.85%), for a net −1.72%; aggregated peak RSS falls 9,560 → 5,360 GiB over the 2,585 common modules. The elaboration cost is duplication the module system forces: a proof whose statement embeds a section variable is copied into each consuming module rather than exported, so theorem occurrences rise 26,985 → 30,287 while the set of names is unchanged. Branch `treant/05-modularize` now carries the converted tree.

**Stages 06–09 were re-run on top of the applied modularize.** Only two of them changed the tree: imports narrowed 36,216 clauses in 1,831 files (733 reverted), and instances accepted two shortcuts; merge found no wrapper modules and the second dead_modules pass found nothing orphaned, both because a module tree has no thin import-only files. The four were measured together in one instrumented pass: 52.68T → 52.25T (−0.82%), imports 13.52T → 13.32T, elaboration 39.16T → 38.93T.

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
