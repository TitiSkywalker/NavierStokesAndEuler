# Stage 03 — dead_theorems

This branch is stage 03 of Treant's performance run on this project: it deletes every theorem and plain `def` that no protected declaration reaches in the whole-project forest. It is built on `treant/02-dead_commands`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

The step read the `forest` of the stage-02 tree, started from the protected set (every declaration in a root file, every `@[...]`-tagged or `attribute` target, every non-`theorem`/`def` kind, every name a `macro`/`notation`/`export`/`deriving` command writes, and everything those reach through commands) and removed the rest: 11,253 declarations in 1,413 files, 140,456 lines. The gate took 3 builds; no failing file stayed red, so nothing was restored.

| | |
|---|---|
| operation | `dead_theorems` |
| edits | 11,253 declarations in 1,413 files, 140,456 lines |
| kept, reverted | 11,253 removed, 0 unlocatable; 3 builds, nothing restored |

## Effect

Same units and module set as every stage: every module of the tree, one thread each, `perf stat -e instructions:u`, the three Euler sync-elaboration failures excluded everywhere (they elaborate here, once their failing declarations are gone, but they are kept out of every total for comparability with base).

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 02 | 64.49T | — | −3.91% |
| stage 03 (`treant/03-dead_theorems`) | 55.28T | **−14.27%** | **−17.62%** |

Import loading is unchanged (16.25T → 16.23T, −0.03%); the drop is all elaboration (48.25T → 39.06T, −19.06%). Per-module peak RSS falls slightly: max 7.02 → 6.91 GiB, p99 6.94 → 6.86 GiB, sum over common modules 9,611 → 9,537 GiB (−0.78%).

## Verification

The build gate is green in 3 builds, with no restored file. The post-build of `NavierStokes Euler ComparatorChallenges` succeeds (11,350 jobs) with the same four `sorry` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`. The statement guard is byte-identical to base (diff empty), and the axioms of the four kept theorems are unchanged.

## The diff

`git diff treant/02-dead_commands..treant/03-dead_theorems`: 1,413 files, 140,456 deletions, 64 insertions (whitespace left where a declaration's trailing blank line was shared). The largest are `NavierStokes/CorrectionStep.lean` (4,702 lines), `Euler/EulerProof.lean` (4,477), `NavierStokes/CorrectionInitialization.lean` (1,819), `NavierStokes/ParticularWaveBounds.lean` (1,370) and `NavierStokes/SignedWaveUpdate.lean` (1,010).

## Where this sits

Previous stage: `treant/02-dead_commands`. Next stage: `treant/04-speedup_trials`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
