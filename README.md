# Stage 08 — imports

This branch is stage 08 of Treant's performance run on this project: it gives each file the exact set of imported modules it uses. It is built on `treant/07-merge`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

29,020 import edits were attempted in 1,765 files; 654 edits were reverted when the build showed a use the analysis had not seen, and 29,068 lines were inserted / 1,392 deleted. The build gate took multiple rounds of restore.

| | |
|---|---|
| operation | `imports` |
| edits | 29,020 edits in 1,765 files (654 reverted) |
| kept, reverted | 28,366 kept, 654 reverted |

## Effect

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| stage 06 (`treant/06-privatize`) | 50.67T | — | −24.49% |
| stage 07 (`treant/07-merge`) | 50.62T | −0.10% | −24.57% |
| stage 08 (`treant/08-imports`) | 50.24T | **−0.76%** | **−25.14%** |

Per-module peak RSS: mean 2.03 GiB, p99 3.81 GiB, max 4.02 GiB; aggregated RSS 5,213 GiB. Build disk 7.35 GB.

## Verification

The build gate is green with the 654 reverted clauses restored. The post-build succeeds with the same four `sorry` warnings; the statement guard is byte-identical and the axioms are unchanged.

## The diff

`git diff treant/07-merge..treant/08-imports`: 1,765 files, 29,068 insertions, 1,392 deletions.

## Where this sits

Previous stage: `treant/07-merge`. Next stage: `treant/09-dead_modules`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
