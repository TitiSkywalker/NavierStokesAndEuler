# Stage 07 — merge

This branch is stage 07 of Treant's performance run on this project: it folds thin wrapper modules into what they wrap. It is built on `treant/06-privatize`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

13 of 13 planned wrapper modules were folded into their sole importers, 64 files touched, in one build.

| | |
|---|---|
| operation | `merge` |
| edits | 13 wrappers folded in, 64 files (3,642 / 3,543 lines) |
| kept, reverted | 13 of 13 merged, 0 skipped, 0 reverted |

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 05 (`treant/05-modularize`) | 50.67T | — | −24.49% |
| stage 06 (`treant/06-privatize`) | 50.67T | +0.00% | −24.49% |
| stage 07 (`treant/07-merge`) | 50.62T | **−0.10%** | **−24.57%** |

Per-module peak RSS: mean 2.07 GiB, p99 3.82 GiB, max 6.50 GiB; aggregated RSS 5,334 GiB. Build disk 7.53 GB.

## Verification

The build gate is green in one build with nothing restored. The post-build succeeds with the same four `sorry` warnings as base; the statement guard is byte-identical and the axioms are unchanged.

## The diff

`git diff treant/06-privatize..treant/07-merge`: 64 files, 3,642 deletions, 3,543 insertions.

## Where this sits

Previous stage: `treant/06-privatize`. Next stage: `treant/08-imports`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
