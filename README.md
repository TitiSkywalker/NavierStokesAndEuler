# Stage 2 — dead_theorems

This branch is stage 2 of Treant's performance run on this project: deletes theorems and defs nothing kept reaches. It is built on `01-dead_commands`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

11,253 declarations in 1,413 files.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `01-dead_commands` | 64.49T | — | — |
| stage 2 (`treant/02-dead_theorems`) | 55.31T | **−14.24%** | **−17.58%** |

Peak RSS mean / p99 / max: 3.70 / 6.86 / 6.91 GiB. Build disk: 9.28 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `01-dead_commands`. Next stage: `03-speedup_trials`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
