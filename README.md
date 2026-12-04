# Treant performance run: how this tree was optimized

> **What this is.** Treant is an optimizer for Lean projects. This fork holds its result on this project, one branch per optimization step, each on top of the one before, starting from `f9e8bc5` (2,659 Lean files). Every number below is instructions retired by Lean's own elaboration, measured module by module, so it does not depend on machine load. The original README of the project is at the bottom.

## Result

**The optimized tree needs 21.20% fewer instructions to elaborate than `f9e8bc5`, with the same theorems, the same statements and the same axioms.**

| tree | total | import loading | elaboration |
|---|---|---|---|
| `f9e8bc5` (base) | 6.7106e13 | 1.6857e13 (25.1%) | 5.0269e13 |
| **final (`treant/10-kernel`)** | **5.2878e13 (−21.20%)** | 1.5853e13 (−5.96%) | 3.7025e13 (−26.35%) |

A full `lake build NavierStokes Euler ComparatorChallenges` falls from 72.68e12 to 56.53e12 instructions (−22.22%); its wall time, 605 s to 373 s, is logistics, not a result.

Memory and disk move the same way:

| | base | final | change |
|---|---|---|---|
| peak RSS per module, p50 | 3.76 GiB | 3.71 GiB | −1.3% |
| peak RSS per module, p99 | 6.88 GiB | 4.54 GiB | −34.0% |
| the project's own `.lake/build` | 9.57 GB | 8.46 GB | −11.6% |
| source lines | 641,332 | 478,698 | −25.4% |

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile's options) against the tree's own compiled files, under `perf stat -e instructions:u`; the imports column repeats that for the header alone, and elaboration is the difference. Repeat runs agree within ±0.02%. Three Euler modules, `Euler.PacketJoinedResidualFields`, `Euler.PacketResidualTailActual` and `Euler.PacketSourceResidualFields`, fail under synchronous elaboration in the base tree (the final tree elaborates them, for 2.21e10); excluding them from both trees gives 5.2856e13, −21.24%. Memory is each `lean` run's peak RSS from `wait4` on the same single-thread run; disk is the project's own artifacts by category, with the packages (Mathlib) counted apart, 7.18 GB and identical on both sides. Both are load-independent.

## What was optimized

Ten operations, in the order they ran. The effect column is that step's own share of the whole-project cost, measured by re-running the whole-tree det cost after the step; `modularize` is the one step that did not land.

| operation | what it does | edits | effect |
|---|---|---|---|
| `dead_modules` | deletes modules no kept file reaches | 74 of 2,659 modules, 26,013 lines | −3.91% |
| `dead_commands` | deletes inert commands (`#check`, …) | 0 commands | 0 |
| `dead_theorems` | deletes theorems and definitions nothing kept reaches | 11,253 declarations in 1,413 files, 140,456 lines | **−14.23%** |
| `speedup_trials` | drops `simp` arguments that do not change the goal, `nlinarith` → `linarith`, `simpa` → term, each kept only if its file gets measurably cheaper | 2,016 edits in 684 files | **−3.07%** |
| `modularize` | turns files into `module` files, repairing the proofs the module system breaks | attempted; 46 repair edits in 22 files; **failed, undone** | — |
| `merge` | folds thin wrapper modules into what they wrap | 13 of 13 wrappers, 64 files | −0.12% |
| `imports` | gives each file the exact set of imported modules it uses | 8,652 edits in 1,583 files | −0.57% |
| `dead_modules` (second pass) | deletes what the import edits orphaned | 1 module | −0.02% |
| `instances` | adds shortcut instances for slow, repeated typeclass searches | 2 shortcuts | −0.54% |
| `kernel` | re-proves a slowly checked `rfl` as `by ext <;> rfl` | 0 statements | 0 |

Three levers carry the run: deleting declarations nothing kept reaches (−14.23%), deleting modules nothing reaches (−3.91%), and rewriting tactic forms that cost more than they need (−3.07%). The structural steps after them — `merge`, `imports`, the second `dead_modules`, `instances` — add 1.25 points together.

`speedup_trials` kept, by operator (tried / compiled / kept): drop-`simp`-argument 39,425 / 3,388 / 642, `nlinarith` → `linarith` 2,082 / 1,267 / 1,258, `simpa` → term 562 / 281 / 116; `EulerProof.lean` hit the per-file budget after 41 of 526 candidates. The two shortcuts, and where they sit:

| module | shortcut | module cost |
|---|---|---|
| `Euler.CylinderSobolevSpace` | `ContinuousAdd ↥(SobolevSpace period q)` | 234.4G → 193.3G together (−17.5%) |
| `Euler.SourcePotentialTimeCoefficient` | `DistribSMul ℝ C(K, Space →ᵇ Space →L[ℝ] ℝ)` | |

## Stages

Every stage is a branch, each one build-gated and statement-guarded before it was kept. Δ is against the stage before it; the cumulative figures are on the work tree, the one the pipeline built stage by stage.

| # | branch | operation | edits | Δ | cumulative |
|---|---|---|---|---|---|
| 01 | `treant/01-dead_modules` | dead_modules | 74 modules, 26,013 lines | −3.91% | −3.91% |
| 02 | `treant/02-dead_commands` | dead_commands | 0 | 0 | −3.91% |
| 03 | `treant/03-dead_theorems` | dead_theorems | 11,253 declarations, 1,413 files | −14.23% | −17.58% |
| 04 | `treant/04-speedup_trials` | speedup_trials | 2,016 edits, 684 files | −3.07% | −20.11% |
| 05 | — (no branch) | modularize | failed, undone | — | −20.11% |
| 06 | `treant/06-merge` | merge | 13 wrappers, 64 files | −0.12% | −20.20% |
| 07 | `treant/07-imports` | imports | 8,652 edits, 1,583 files | −0.57% | −20.66% |
| 08 | `treant/08-dead_modules` | dead_modules | 1 module | −0.02% | −20.67% |
| 09 | `treant/09-instances` | instances | 2 shortcuts | −0.54% | −21.11% |
| 10 | `treant/10-kernel` | kernel | 0 | 0 | −21.11% |

The work tree ends at 5.2942e13; the patches replayed on a fresh clone and rebuilt from scratch measure 5.2878e13, 0.12% lower, the difference between an incrementally built tree and a clean one. `treant/baseline` is a build of `f9e8bc5` itself.

## Per module

2,568 modules are in both trees and elaborate in both; 2,397 got cheaper. The ten largest absolute changes are all drops:

| module | base | final | change |
|---|---|---|---|
| `Euler.EulerProof` | 1.73T | 1.22T | −29.4% |
| `NavierStokes.ActualReferenceRebase` | 315G | 80.3G | −74.5% |
| `NavierStokes.ShapedWaitBounds` | 195G | 35.9G | −81.6% |
| `NavierStokes.CorrectionStep` | 288G | 146G | −49.5% |
| `NavierStokes.ActivationCone` | 204G | 63.0G | −69.1% |
| `NavierStokes.BasePhaseGeometry` | 164G | 62.0G | −62.1% |
| `NavierStokes.PulseCone` | 210G | 124G | −41.2% |
| `NavierStokes.TailCone` | 179G | 94.0G | −47.4% |
| `NavierStokes.ActualCandidateConstruction` | 313G | 230G | −26.8% |
| `NavierStokes.OutgoingEntranceCone` | 172G | 88.8G | −48.4% |

171 modules got more expensive, by 1.65e11 in total. The six largest rises all absorbed a wrapper module, so their figure now includes the wrapper's cost:

| module | base | final | change | why |
|---|---|---|---|---|
| `NavierStokes.RadialAlias` | 12.9G | 59.3G | +358% | absorbed `TransportPrimitive` by merge |
| `NavierStokes.AxisProfile` | 14.0G | 50.0G | +258% | absorbed `AxisSeries` by merge |
| `NavierStokes.ClosedIntervalCk` | 20.9G | 44.8G | +115% | absorbed `ClosedIntervalCkOperators` by merge |
| `NavierStokes.DiophantineGraph` | 13.2G | 26.2G | +98% | absorbed `TorusInverse` by merge |
| `NavierStokes.PulseGrowth` | 8.7G | 16.9G | +93% | absorbed `GaussianEnvelope` by merge |
| `Euler.QuadraticSource` | 15.7G | 22.2G | +41% | absorbed `QuadraticCoefficients` by merge |

## Verification

- **Round trip.** The seven non-empty stage patches, applied in order to a fresh clone of `f9e8bc5`, reproduce the work tree byte for byte (`ROUNDTRIP IDENTICAL`); the steps that edited nothing contribute no patch.
- **Build.** A from-scratch `lake build NavierStokes Euler ComparatorChallenges` on that tree is green: rc=0, 11,336 jobs, 56.53e12 instructions:u, 373 s.
- **Statements.** The statement guard of the four kept comparator theorems is byte-equal to base, in every root module that defines them.
- **Axioms.** Identical to base: `[propext, Classical.choice, Quot.sound]` in the solution modules; the two challenge modules keep their by-design `sorryAx`.
- **`sorry`.** Four warnings, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`, the same declarations as base.
- **Size.** 2,659 → 2,571 modules, 641,332 → 478,698 lines, 33.72 → 24.47 MB, 51,018 → 37,523 declarations, 38,554 → 27,028 theorems.

## Reproduce

Branches `treant/01`…`treant/10` here, one per step, plus `treant/baseline`; each contains exactly what that step changed. The config is [`experiments/treant-perf/optimize.toml`](experiments/treant-perf/optimize.toml), with [`optimize-imports.toml`](experiments/treant-perf/optimize-imports.toml) adding the predict pre-pass for the imports step. The experiment artifacts — per-step patches, reports, measurement tables, configs and scripts — are under [`experiments/treant-perf/`](experiments/treant-perf/).

To re-measure a tree, with the Treant package importable:

```
python experiments/treant-perf/det_cost.py run <tree> <out-prefix> -w 64                  # instructions and peak RSS per module
python experiments/treant-perf/det_cost.py run <tree> <out-prefix>.head -w 64 --header-only  # the import header alone
python experiments/treant-perf/fulltotal.py <out-prefix>                                 # whole-tree total, imports/elaboration split
```

## Not applied, and caveats

- **`modularize` is not part of this run.** It converted 2,583 library files and applied 46 repair edits in 22 files, but the build stayed red in `Euler/PacketInitialSmoothLimit.lean` and `NavierStokes/CorrectionStep.lean` (theorems exported from a module whose definitions are not exposed), so the pipeline undid it. A later run with Treant's improved repair, and its duplicate-not-import policy for the three Euler files whose `variable` types embed an anonymous proof (`PacketForcingBounds`, `PacketKnownTermBounds`, `PacketKnownTermSums`), builds green; over the 2,656 modules both trees elaborate it measures **−0.39%** (imports −16.63%, elaboration +5.05%). On this project `module` files buy import loading, not elaboration.
- **`proof_mutation` and the proof-rewriting line** are not part of this run: they change proofs for readability, not build cost.
- **Three Euler modules** (`Euler.PacketJoinedResidualFields`, `Euler.PacketResidualTailActual`, `Euler.PacketSourceResidualFields`) fail under synchronous elaboration and are left out of the per-stage det totals, as in the base tree.
- **The measurements ran on a shared machine.** The 256 cores carried a live FLT pipeline for the whole run; instruction counts and per-module RSS are load-independent, the per-stage wall times and utilisation in `meas/` are not.
- **The single-step command-line mode had a defect.** One `--step` per invocation renames each step's patch directory by offset, so the second `dead_modules` run deleted the first one's directory; the patch was restored from `stages/01-dead_modules/` and the round trip is identical. A single `steps = "all"` run is unaffected.

The project's original README is [here](https://github.com/openai/NavierStokesAndEuler/blob/main/README.md) (the text this fork's `f9e8bc5` carried).
