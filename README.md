# Stage 07 — imports

This branch is stage 07 of Treant's performance run on this project: it gives each file the exact set of imported modules it uses. It is built on `treant/06-merge`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2,808 import clauses were narrowed in 141 files; 2,401 edits were reverted when the build showed a use the analysis had not seen, and prediction added one clause in one file. The build gate took 4 builds.

| | |
|---|---|
| operation | `imports` |
| edits | 2,808 edits in 141 files (−2,231 / +821 lines) |
| kept, reverted | 407 kept, 2,401 reverted |

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 05 (`treant/05-modularize`) | 50.50T | — | −24.75% |
| stage 06 (`treant/06-merge`) | 50.43T | −0.13% | −24.85% |
| stage 07 (`treant/07-imports`) | 50.42T | **−0.02%** | **−24.86%** |

Import loading falls 13.46T → 13.46T and elaboration 36.97T → 36.97T: on a module tree this step has almost nothing left to do, because `modularize` already wrote each file's exact `public import` set. Per-module peak RSS is unchanged (mean 2.08 GiB, p99 3.98 GiB, max 6.50 GiB, aggregate 5,348 GiB).

## Verification

The build gate is green in 4 builds with 2,401 clauses restored. The post-build succeeds with the same four `sorry` warnings; the statement guard is byte-identical and the axioms are unchanged.

## The diff

`git diff treant/06-merge..treant/07-imports`: 141 files, 2,231 deletions, 821 insertions.

## Where this sits

Previous stage: `treant/06-merge`. Next stage: `treant/08-dead_modules`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
