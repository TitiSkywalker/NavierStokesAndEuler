# Stage 09 — dead_modules (second pass)

This branch is stage 09 of Treant's performance run on this project: it deletes the modules the import edits orphaned. It is built on `treant/08-imports`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

Nothing: 0 of 2,572 modules were orphaned. A `module` file is named by its own file and reached through explicit imports, so narrowing those imports left no module unreachable.

| | |
|---|---|
| operation | `dead_modules` |
| edits | 0 of 2,572 modules deleted |
| kept, reverted | — |

## Effect

None — the tree is byte-identical to stage 08.

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 08 (`treant/08-imports`) | 50.24T | — | −25.14% |
| stage 09 (`treant/09-dead_modules`) | 50.24T | 0 | −25.14% |

Per-module peak RSS: mean 2.03 GiB, p99 3.81 GiB, max 4.02 GiB; aggregated RSS 5,213 GiB. Build disk 7.35 GB.

## Verification

The build gate is green in one build and the tree is unchanged, so the guard and axioms carry over.

## The diff

`git diff treant/08-imports..treant/09-dead_modules` is empty.

## Where this sits

Previous stage: `treant/08-imports`. Next stage: `treant/10-instances`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
