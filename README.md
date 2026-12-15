# Stage 1 — dead_commands

This branch is stage 1 of Treant's performance run on this project: deletes inert commands (`#check`, `example`, …). It is built on `base (f9e8bc5)`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

none outside the roots.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `base (f9e8bc5)` | 67.11T | — | — |
| stage 1 (`treant/01-dead_commands`) | 64.49T | **−3.90%** | **−3.90%** |

Peak RSS mean / p99 / max: 3.73 / 6.94 / 7.02 GiB. Build disk: 9.57 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `base (f9e8bc5)`. Next stage: `02-dead_theorems`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
