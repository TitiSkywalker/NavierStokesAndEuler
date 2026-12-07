# Stage 08 — dead_modules (second pass)

This branch is stage 08 of Treant's performance run on this project: it deletes the modules the import edits orphaned. It is built on `treant/07-imports`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

Nothing: 0 of 2,572 modules were orphaned. A `module` file is named by its own file and reached through explicit imports, so narrowing those imports left no module unreachable.

| | |
|---|---|
| operation | `dead_modules` |
| edits | 0 of 2,572 modules deleted |
| kept, reverted | — |

## Effect

None — the tree is byte-identical to stage 07.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 07 (`treant/07-imports`) | 50.42T | — | −24.86% |
| stage 08 (`treant/08-dead_modules`) | 50.42T | 0 | −24.86% |

## Verification

The build gate is green in one build and the tree is unchanged, so the guard and axioms carry over.

## The diff

`git diff treant/07-imports..treant/08-dead_modules` is empty.

## Where this sits

Previous stage: `treant/07-imports`. Next stage: `treant/09-instances`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
