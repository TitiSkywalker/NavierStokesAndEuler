# Stage 3 — speedup_trials

This branch is stage 3 of Treant's performance run on this project: drops `simp` arguments that do not change the goal, `simpa` → term, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper. It is built on `02-dead_theorems`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2,202 edits in 752 files.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `02-dead_theorems` | 55.31T | — | — |
| stage 3 (`treant/03-speedup_trials`) | 53.60T | **−3.09%** | **−20.13%** |

Peak RSS mean / p99 / max: 3.70 / 6.86 / 6.91 GiB. Build disk: 9.28 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `02-dead_theorems`. Next stage: `04-modularize`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
