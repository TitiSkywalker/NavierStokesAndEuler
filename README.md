# Stage 5 — privatize

This branch is stage 5 of Treant's performance run on this project: marks declarations private when no other module uses them; build-gated, kept declarations excluded. It is built on `04-modularize`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

40 marks in 27 files.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `04-modularize` | 50.67T | — | — |
| stage 5 (`treant/05-privatize`) | 50.67T | **+0.00%** | **−24.49%** |

Peak RSS mean / p99 / max: 2.07 / 3.82 / 6.50 GiB. Build disk: 7.51 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `04-modularize`. Next stage: `06-merge`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
