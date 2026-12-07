# Stage 06 — merge

This branch is stage 06 of Treant's performance run on this project: it folds thin wrapper modules into what they wrap. It is built on `treant/05-modularize`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

13 of 13 planned wrapper modules were folded into their sole importers, 64 files touched (−4,211 / +3,834 lines), in one build. The wrappers are import-only files that exist again once the library is a set of `module` files: on the earlier conversion, where risky files were duplicated into their consumers, this step found nothing to fold.

| | |
|---|---|
| operation | `merge` |
| edits | 13 wrappers folded in, 64 files |
| kept, reverted | 13 of 13 merged, 0 skipped, 0 reverted |

## Effect

Whole tree; the modules the merge deletes are counted in the tree total but not in the common-module figure.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 04 (`treant/04-speedup_trials`) | 53.60T | — | −20.14% |
| stage 05 (`treant/05-modularize`) | 50.50T | −5.78% | −24.75% |
| stage 06 (`treant/06-merge`) | 50.43T | **−0.13%** | **−24.85%** |

Import loading is flat (13.52T → 13.46T) and elaboration 36.98T → 36.97T; the gain is the 13 modules that stop existing. On the 2,569 modules present in every stage the same change costs +0.35%, because the absorbed wrappers' work moves into their importers. Per-module peak RSS: mean 2.08 GiB, p99 3.99 GiB, max 6.50 GiB, aggregate 5,351 GiB.

## Verification

The build gate is green in one build with nothing restored. The post-build succeeds with the same four `sorry` warnings as base; the statement guard is byte-identical and the axioms are unchanged.

## The diff

`git diff treant/05-modularize..treant/06-merge`: 64 files, 4,211 deletions, 3,834 insertions.

## Where this sits

Previous stage: `treant/05-modularize`. Next stage: `treant/07-imports`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
