# Stage 9 — instances

This branch is stage 9 of Treant's performance run on this project: adds shortcut instances for slow, repeated typeclass searches. It is built on `08-dead_modules`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2 shortcuts in 2 files.

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `08-dead_modules` | 50.24T | — | — |
| stage 9 (`treant/09-instances`) | 50.18T | **−0.12%** | **−25.23%** |

Peak RSS mean / p99 / max: 2.03 / 3.82 / 4.04 GiB. Build disk: 7.32 GB.

## Verification

The build gate is green. The statement guard of the four kept theorems is byte-identical to base and the axioms are unchanged.

## Where this sits

Previous stage: `08-dead_modules`. Next stage: `none (final)`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
