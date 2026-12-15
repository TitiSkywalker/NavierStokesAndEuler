# Stage 6 — merge

This branch is stage 6 of Treant's performance run on this project: folds thin wrapper modules into what they wrap. It is built on `05-privatize`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

13 wrappers, 64 files.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `05-privatize` | 50.67T | — | — |
| stage 6 (`treant/06-merge`) | 50.62T | **−0.10%** | **−24.57%** |

Peak RSS mean / p99 / max: 2.07 / 3.82 / 6.50 GiB. Build disk: 7.53 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `05-privatize`. Next stage: `07-imports`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
