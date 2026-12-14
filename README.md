# Stage 10 — instances

This branch is stage 10 of Treant's performance run on this project: it adds shortcut instances for slow, repeated typeclass searches, judged per module and integrated in one batch build. It is built on `treant/09-dead_modules`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2 shortcut instances were accepted in 2 modules, +13 lines, in one integration build. The two largest module wins are 281.6G → 237.8G instructions (−15.6%) and 112.4G → 96.1G (−14.5%).

| | |
|---|---|
| operation | `instances` |
| edits | 2 shortcut instances in 2 modules (+13 lines) |
| kept, reverted | 2 accepted in one batch build, none reverted |

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 08 (`treant/08-imports`) | 50.24T | — | −25.14% |
| stage 09 (`treant/09-dead_modules`) | 50.24T | 0 | −25.14% |
| stage 10 (`treant/10-instances`, final) | 50.18T | **−0.12%** | **−25.23%** |

Import loading is flat and elaboration falls with the shortcuts.

Per-module peak RSS: mean 2.03 GiB, p99 3.82 GiB, max 4.04 GiB; aggregated RSS 5,222 GiB. Build disk 7.32 GB.

## Verification

The build gate is green in one integration build with nothing reverted. The post-build succeeds with the same four `sorry` warnings as base; the statement guard is byte-identical to base and the axioms are unchanged.

## The diff

`git diff treant/09-dead_modules..treant/10-instances`: 2 files, 13 insertions.

## Where this sits

Previous stage: `treant/09-dead_modules`. Next stage: none — this is the final performance tree of the run. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
