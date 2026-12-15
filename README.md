# Stage 7 — imports

This branch is stage 7 of Treant's performance run on this project: gives each file the exact set of imported modules it uses. It is built on `06-merge`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

29,020 edits in 1,765 files (654 reverted).

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `06-merge` | 50.62T | — | — |
| stage 7 (`treant/07-imports`) | 50.24T | **−0.76%** | **−25.14%** |

Peak RSS mean / p99 / max: 2.03 / 3.81 / 4.02 GiB. Build disk: 7.35 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `06-merge`. Next stage: `08-dead_modules`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
