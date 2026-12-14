# Stage 05 — modularize

This branch is stage 05 of Treant's performance run on this project: it turns the `NavierStokes` and `Euler` libraries into Lean `module` files. It is built on `treant/04-speedup_trials`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

2,581 files of the two libraries became `module` files; each lists the modules it actually uses as `public import`s instead of importing its library's aggregate header. Two root umbrellas were converted, 1,199 redundant import lines were trimmed in 657 files, and the build gate took 5 repair edits in 3 rounds. A file whose `variable` embeds a proof is emitted once and shared with `set_option backward.proofsInPublic true`, instead of being copied into every module that imports it.

| | |
|---|---|
| operation | `modularize` |
| edits | 2,581 files converted, 5 repair edits, 2 root umbrellas (2,583 files changed, −7,075 / +18,920 lines) |
| kept, reverted | all of `NavierStokes` and `Euler` converted; nothing reverted |

## Effect

Whole tree, one thread per module, `perf stat -e instructions:u`; base is the stage-04 tree the step started from.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 04 (`treant/04-speedup_trials`) | 53.60T | — | −20.14% |
| stage 05 (`treant/05-modularize`) | 50.67T | **−5.45%** | **−24.49%** |


Per-module peak RSS: mean 3.71 → 2.07 GiB, p99 6.75 → 3.82 GiB, max 6.93 → 6.50 GiB; aggregated RSS 9,587 → 5,354 GiB. Build disk 8.86 → 7.52 GB.

## Verification

The build gate is green after three repair rounds and one `proofsInPublic` re-add. A post-build of `NavierStokes Euler ComparatorChallenges` succeeds with the same four `sorry` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`. The statement guard of the four roots and the four kept theorems is byte-identical to base, and the axioms are unchanged.

## The diff

`git diff treant/04-speedup_trials..treant/05-modularize`: 2,583 files, 18,920 insertions, 7,075 deletions — the per-file `public import` lists that replace the aggregate headers.

## Where this sits

Previous stage: `treant/04-speedup_trials`. Next stage: `treant/06-privatize`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
