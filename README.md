# Stage 09 — instances

This branch is stage 09 of Treant's performance run on this project: it adds shortcut instances for slow, repeated typeclass searches, judged per module and integrated in one batch build. It is built on `treant/08-dead_modules`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

Every module of the project was traced (`top = 0`, no typeclass-cost floor), its searches screened against the stated instance, and the survivors compiled and judged on the module's own instruction count, placement local. 11 shortcuts were accepted in 11 modules, +42 lines, in one integration build.

| | |
|---|---|
| operation | `instances` |
| edits | 11 shortcut instances in 11 modules (+42 lines) |
| kept, reverted | 11 accepted in one batch build, none reverted |

The two largest module wins are 803.0G → 708.7G instructions (−11.7%) and 59.1G → 47.2G (−20.2%).

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 07 (`treant/07-imports`) | 50.42T | — | −24.86% |
| stage 08 (`treant/08-dead_modules`) | 50.42T | 0 | −24.86% |
| stage 09 (`treant/09-instances`, final) | 50.33T | **−0.19%** | **−25.00%** |

Import loading is flat (13.46T) and elaboration falls 36.97T → 36.87T (−0.25%). Per-module peak RSS: mean 2.08 GiB, p50 2.09 GiB, p99 3.99 GiB, max 6.50 GiB, aggregate 5,353 GiB.

## Verification

The build gate is green in one integration build with nothing reverted. The post-build succeeds with the same four `sorry` warnings as base; the statement guard is byte-identical to base and the axioms are unchanged. No module fails under synchronous elaboration.

## The diff

`git diff treant/08-dead_modules..treant/09-instances`: 11 files, 42 insertions.

## Where this sits

Previous stage: `treant/08-dead_modules`. Next stage: none — this is the final tree of the run. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
