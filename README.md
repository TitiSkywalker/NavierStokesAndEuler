# Stage 01 — dead_modules

This branch is stage 01 of Treant's performance run on this project: it deletes the library modules that no root file reaches, directly or through imports. It is built on `treant/baseline`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

The step read every module's import header, kept what the four root files reach, and deleted the rest: 74 of 2,659 library modules, 26,013 lines, 1,382,125 bytes. It planned 74 deletions, restored none, and one `lake build` confirmed that every remaining module still elaborates.

| | |
|---|---|
| operation | `dead_modules` |
| edits | 74 files deleted, 26,013 lines |
| kept, reverted | kept 74 of 74, restored 0 |

## Effect

Instructions to elaborate every module of the tree once, on one thread, under `perf stat -e instructions:u`, over the modules that elaborate (2,656 at base, 2,582 after the deletions; three Euler modules fail under synchronous elaboration in every tree and are excluded everywhere).

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 01 (`treant/01-dead_modules`) | 64.48T | **−3.91%** | **−3.91%** |

Import loading falls 16.86T → 16.25T (−3.59%) and elaboration 50.25T → 48.23T (−4.02%). The 74 deleted modules are the whole difference; the surviving modules are flat (common-module total −0.01%, inside the ±0.02% repeat-run agreement).

## Verification

The step's build gate is green (2 builds, nothing restored). The post-build of `NavierStokes Euler ComparatorChallenges` succeeds (11,350 jobs) with the same four `declaration uses 'sorry'` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`. The statement guard prints the same 8 lines as base for the four root modules and the four kept theorems (`guard.txt`, diff empty), and the axioms are unchanged.

## The diff

`git diff treant/baseline..treant/01-dead_modules`: 74 files, 26,013 deletions, no insertions. The largest deletions are `NavierStokes/CorrectionInitializationNoOptions.lean` (4,961 lines), `NavierStokes/WaveStageContinuation.lean` (1,744), `NavierStokes/ActualParticularPhysicalData.lean` (1,617), `NavierStokes/InitialHarmonicContinuation.lean` (1,232) and `NavierStokes/ActualCorrectionModels.lean` (848).

## Where this sits

Previous stage: `treant/baseline`. Next stage: `treant/02-dead_commands`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
