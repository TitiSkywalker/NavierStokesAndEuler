# Stage 06 — privatize

This branch is stage 06 of Treant's performance run on this project: it marks declarations `private` when no module outside the declaring one uses them. It is built on `treant/05-modularize`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

40 declarations in 27 files were marked `private`. Candidates come from the module reference graph; declarations reached from another module, attributes, `structure`/`class`/`inductive`/`instance` declarations, source-private names, and the pipeline's kept root theorems are left public. The build gate was green in one round; nothing was reverted.

| | |
|---|---|
| operation | `privatize` |
| edits | 40 marks in 27 files (+40 / −40 lines) |
| kept, reverted | 40 marked, 0 reverted |

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 05 (`treant/05-modularize`) | 50.67T | — | −24.49% |
| stage 06 (`treant/06-privatize`) | 50.67T | **+0.00%** | **−24.49%** |

The stage is a privacy/API surface step, not a speed step: 40 marks move no measurable instructions. The four kept comparator theorems and the roots remain public, so the statement guard is unchanged.

Per-module peak RSS: mean 2.07 GiB, p99 3.82 GiB, max 6.50 GiB; aggregated RSS 5,355 GiB. Build disk 7.51 GB.

## Verification

The build gate is green in one round; 40 marks kept, 0 reverted. The post-build succeeds with the same four `sorry` warnings as base; the statement guard is byte-identical and the axioms are unchanged.

## The diff

`git diff treant/05-modularize..treant/06-privatize`: 27 files, 40 insertions, 40 deletions.

## Where this sits

Previous stage: `treant/05-modularize`. Next stage: `treant/07-merge`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
