# Stage 4 — modularize

This branch is stage 4 of Treant's performance run on this project: turns `NavierStokes` and `Euler` into `module` files, each listing the imports it uses. It is built on `03-speedup_trials`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2,581 files, 5 repair edits; 2,581 stripped, 1 added back.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `03-speedup_trials` | 53.60T | — | — |
| stage 4 (`treant/04-modularize`) | 50.67T | **−5.45%** | **−24.49%** |

Peak RSS mean / p99 / max: 2.07 / 3.82 / 6.50 GiB. Build disk: 7.52 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `03-speedup_trials`. Next stage: `05-privatize`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
