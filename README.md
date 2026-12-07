# Stage 05 — modularize

This branch is stage 05 of Treant's performance run on this project: it turns the `NavierStokes` and `Euler` libraries into Lean `module` files. It is built on `treant/04-speedup_trials`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2,581 files of the two libraries became `module` files; each lists the modules it actually uses as `public import`s instead of importing its library's aggregate header. Two repair edits in one file (`ActualInitialization.lean`, `unexport`) were needed, and the build gate took 5 builds. A file whose `variable` embeds a proof is now emitted once and shared, with `set_option backward.proofsInPublic true`, instead of being copied into every module that imports it — the earlier conversion copied three such files into 237 modules each and paid 4.8 percentage points of elaboration for declarations no consumer used.

| | |
|---|---|
| operation | `modularize` |
| edits | 2,581 files converted, 2 repair edits in 1 file (2,583 files changed, −8,866 / +63,937 lines) |
| kept, reverted | all of `NavierStokes` and `Euler` converted; nothing reverted |

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`; base is the stage-04 tree the step started from.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 04 (`treant/04-speedup_trials`) | 53.60T | — | −20.14% |
| stage 05 (`treant/05-modularize`) | 50.50T | **−5.78%** | **−24.75%** |

Import loading falls 16.25T → 13.52T (−16.82%) and elaboration 37.35T → 36.98T (−0.98%). Per-module peak RSS: mean 3.70 → 2.08 GiB, p50 3.74 → 2.09 GiB, p99 6.86 → 3.99 GiB, max 6.91 → 6.50 GiB, aggregate 9,504 → 5,351 GiB (−43.70%) — a `module` file no longer loads its library's aggregate header.

The declaration count returns to the plain tree's (37,521 declarations, 27,028 theorems); with the copies it was 41,292 and 30,330.

## Verification

The build gate is green in 5 builds with nothing restored. A post-build of `NavierStokes Euler ComparatorChallenges` succeeds with the same four `sorry` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`. The statement guard of the four roots and the four kept theorems is byte-identical to base, and the axioms are unchanged. No module fails under synchronous elaboration.

## The diff

`git diff treant/04-speedup_trials..treant/05-modularize`: 2,583 files, 63,937 insertions, 8,866 deletions — the per-file `public import` lists that replace the aggregate headers.

## Where this sits

Previous stage: `treant/04-speedup_trials`. Next stage: `treant/06-merge`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
