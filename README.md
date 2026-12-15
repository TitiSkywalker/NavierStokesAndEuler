# Stage 8 — dead_modules

This branch is stage 8 of Treant's performance run on this project: deletes modules the import edits orphaned. It is built on `07-imports`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

0 of 2,572 modules.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `07-imports` | 50.24T | — | — |
| stage 8 (`treant/08-dead_modules`) | 50.24T | **0** | **−25.14%** |

Peak RSS mean / p99 / max: 2.03 / 3.81 / 4.02 GiB. Build disk: 7.35 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `07-imports`. Next stage: `09-instances`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
