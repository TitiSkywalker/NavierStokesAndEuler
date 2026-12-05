# Stage 02 — dead_commands

This branch is stage 02 of Treant's performance run on this project: it deletes inert top-level commands (`#check`, `example`, `#eval`, `#guard_msgs` blocks). It is built on `treant/01-dead_modules`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

Nothing. The extractor marked no command in the surviving 2,585 modules inert, so the step planned no edit and wrote an empty patch (`changes.patch` is 0 bytes). This branch is the stage's marker, with this README.

| | |
|---|---|
| operation | `dead_commands` |
| edits | 0 inert commands in 0 files |
| kept, reverted | kept 0 of 0, reverted 0 |

## Effect

No source changed, so the cost is stage 01's, re-measured as a control. Same units and module set as every stage (whole tree, one thread per module, `perf stat -e instructions:u`, three Euler sync-elaboration failures excluded).

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 01 | 64.48T | — | −3.91% |
| stage 02 (`treant/02-dead_commands`) | 64.49T | +0.005% | **−3.91%** |

The +0.005% is inside the ±0.02% repeat-run agreement: the two trees are byte-identical.

## Verification

The step ran one build gate, green, and the statement guard is unchanged. The post-build of `NavierStokes Euler ComparatorChallenges` succeeds (11,350 jobs) with the same four `sorry` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`.

Most of this stage's wall time (312 s) is the first `forest` extraction: 2,585 files in 302 s at 256 workers. Later steps read that cache.

## The diff

`git diff treant/01-dead_modules..treant/02-dead_commands`: nothing. `changes.patch` is empty.

## Where this sits

Previous stage: `treant/01-dead_modules`. Next stage: `treant/03-dead_theorems`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
