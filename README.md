# Treant performance run: how this tree was optimized

> Treant is an optimizer for Lean projects. This fork holds its result on this project, one stage per branch (`treant/01`…`treant/10`), starting from `f9e8bc5`. Every number is instructions retired by Lean's own elaboration, measured module by module, so it does not depend on machine load.

## Result

**The optimized tree needs 21.20% fewer instructions and 2.7% less aggregated RSS to elaborate than `f9e8bc5`, with the same root statements and base axioms; the disk usage drops by 11.6%.**

| tree | instructions | peak RSS (p99 / max) | aggregated RSS | build disk |
|---|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | 7.22 / 7.40 GiB | 10,057 GB | 9.57 GB |
| **final (`treant/10-kernel`)** | **52.88T (−21.20%)** | **4.76 / 7.26 GiB** | **9,787 GB (−2.7%)** | **8.46 GB (−11.6%)** |

Import loading falls 5.96% and elaboration 26.35%. The full build falls from 72.68T to 56.53T instructions (−22.22%).

Peak RSS is the largest peak resident set of a single module; aggregated RSS is the sum of every module's peak, each compiled alone, over the 2,568 modules present in both trees. The peak drops sharply at the tail (p99 7.22 → 4.76 GiB) while the aggregate moves little (−2.7%), because most modules were never at the tail: the large drops are concentrated in a few dozen modules.

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile options) against the tree's own compiled files, under `perf stat -e instructions:u`; peak RSS is that run's kernel-reported maximum (`wait4`), and the aggregated figure sums it over modules. Repeat runs agree within ±0.02%. Three Euler modules fail under synchronous elaboration in both trees (`PacketJoinedResidualFields`, `PacketResidualTailActual`, `PacketSourceResidualFields`) and are excluded everywhere.

## What was optimized

Nine operations ran; `modularize` did not complete. Instructions are that step's own share of the whole-project cost.

| operation | what it does | instructions | peak RSS | aggregated RSS | build disk |
|---|---|---|---|---|---|
| dead_modules | deletes modules no root reaches | **−3.91%** (74 modules, 26,013 lines) | — | — | — |
| dead_commands | deletes inert commands (`#check`, …) | 0 (none outside roots) | — | — | — |
| dead_theorems | deletes theorems and definitions nothing kept reaches | **−14.23%** (11,253 in 1,413 files) | — | — | — |
| speedup_trials | drops `simp` arguments that do not change the goal, `simpa` → term, `grind` → `tauto`, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper | **−3.07%** (2,016 edits in 684 files) | — | — | — |
| modularize | turns `NavierStokes` and `Euler` into `module` files | not included (see below) | — | — | — |
| merge | folds thin wrapper modules into what they wrap | −0.12% (13 wrappers) | — | — | — |
| imports | gives each file the exact set of imported modules it uses | −0.57% (8,652 edits in 1,583 files) | — | — | — |
| dead_modules (second pass) | deletes what the import edits orphaned | −0.02% (1 module) | — | — | — |
| instances | adds shortcut instances for slow, repeated typeclass searches | −0.54% (2 shortcuts, 234.4G → 193.3G on those modules) | — | — | — |
| kernel | re-proves slowly checked `rfl`s | 0 (no slow check above the threshold) | 4.76 / 7.26 GiB | 9,787 GB | 8.46 GB (−11.6%) |

Memory and disk were measured at base and final only; base: peak RSS 7.22 / 7.40 GiB, aggregated 10,057 GB, disk 9.57 GB.

The dominant operation is `dead_theorems` (−14.23%), then `dead_modules` (−3.91%) and `speedup_trials` (−3.07%). `imports` is small here because the project's headers are already narrow; on RH the same step was also small, and the structural `module` conversion is what moved memory there.

**`modularize` is not in this run.** The step is all-or-none, and at run time the repair phase could not make the whole tree green, so it was left out. A later run with the improved repair converts the whole tree green with the same statements and axioms: whole-project instructions −0.39%, import loading −16.63%, elaboration +5.05% (the rise is the duplicate-not-import policy for three risky Euler files, `PacketForcingBounds`, `PacketKnownTermBounds`, `PacketKnownTermSums`), per-module peak RSS summed −43.8%. It is not part of the state table here.

## Per module

2,397 of the 2,568 modules common to both trees got cheaper and 171 more expensive, +1.65e11 instructions in total.

| module | base | final | change |
|---|---|---|---|
| `NavierStokes.WholeDomainInitializationBounds` | 75.9G | 6.2G | −91.8% |
| `NavierStokes.SharpCurrentParticularBounds` | 72.8G | 6.2G | −91.5% |
| `Euler.MeanVelocityOperator` | 71.2G | 8.1G | −88.6% |
| `NavierStokes.AxisInverseFactors` | 47.1G | 5.8G | −87.7% |
| `NavierStokes.MeanResidual` | 56.0G | 7.2G | −87.1% |
| `Euler.FrozenEvolutionGevrey` | 39.7G | 6.3G | −84.1% |

| module | base | final | change |
|---|---|---|---|
| `NavierStokes.RadialAlias` | 12.9G | 59.3G | +357.8% |
| `NavierStokes.AxisProfile` | 14.0G | 50.0G | +258.2% |
| `NavierStokes.ClosedIntervalCk` | 20.9G | 44.8G | +114.6% |
| `NavierStokes.DiophantineGraph` | 13.2G | 26.2G | +98.2% |

The rises are modules whose imports changed shape after the dead-code and merge stages; each still compiles in the same time order of magnitude, and the tree-wide total falls throughout.

## Verification

- **Round trip.** The stage patches, applied in order to a fresh clone of `f9e8bc5`, reproduce this tree exactly.
- **From-scratch build.** Green, 11,336 jobs.
- **Statement guard.** The four comparator theorems' statements are byte-equal to base: `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic`, `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity`.
- **Axioms.** `[propext, Classical.choice, Quot.sound]`, unchanged; `sorryAx` only in the two challenge modules, by design.
- **`sorry`.** Four warnings, all in `ComparatorChallenges/`, exactly as in base.
- **Size.** 2,659 → 2,571 files, 641,332 → 478,698 lines, 51,018 declarations before the run (−26.5%), theorems −29.9%.

## Per-stage detail

Branches `treant/baseline` and `treant/01`…`treant/10`, each with its own README: what it changed, its counts, its effect and the diff to its predecessor. There is no stage-5 branch.

The experiment artifacts (per-step patches and reports, measurement tables, configs, scripts) are under `experiments/treant-perf/`.

The project's original README is [here](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
