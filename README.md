# Stage 04 — speedup_trials

This branch is stage 04 of Treant's performance run on this project: it makes single small edits at recorded tactics and keeps only those that measurably lower their file's instruction count. It is built on `treant/03-dead_theorems`; the whole run is [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## What changed

42,069 candidates were proposed; a replay screen kept 6,003 to compile; each surviving edit was compiled alone under `perf stat` against its file's baseline and kept only if `max(new) < min(baseline)`. 2,202 edits survived in 752 files: 789 dropped `simp` arguments, 1,273 `nlinarith` → `linarith`, 140 `simpa`/`exact` → term. One file (`Euler/EulerProof.lean`) hit the per-file budget and skipped 468 candidates. The build gate took 3 builds and restored nothing.

| | |
|---|---|
| operation | `speedup_trials` |
| edits | 2,202 edits in 752 files, −2,363 / +2,187 lines |
| kept, reverted | 2,202 kept of 6,003 compiled (42,069 proposed); 0 restored |

## Effect

Same units and module set as every stage (whole tree, one thread per module, `perf stat -e instructions:u`, the three Euler sync-elaboration failures excluded).

| tree | instructions | vs previous stage | cumulative |
|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | — | — |
| stage 03 | 55.28T | — | −17.62% |
| stage 04 (`treant/04-speedup_trials`) | 53.57T | **−3.10%** | **−20.17%** |

Import loading is flat (16.23T → 16.23T); the whole drop is elaboration (39.06T → 37.35T, −4.38%). Per-module peak RSS is unchanged (max 6.91 GiB, p99 6.86 GiB, sum 9,548 → 9,556 GiB, +0.09%). The largest module drops are `Euler.EulerProof` (−12.00%, −164.5G), `NavierStokes.ActivationCone` (−68.57%), `NavierStokes.BasePhaseGeometry` (−61.51%) and `NavierStokes.TailCone` (−46.99%).

## Verification

The build gate is green in 3 builds with nothing restored. The post-build of `NavierStokes Euler ComparatorChallenges` succeeds (11,350 jobs) with the same four `sorry` warnings as base, all in `ComparatorChallenges/{NavierStokes,Euler}.lean`. The statement guard is byte-identical to base and the axioms are unchanged.

## The diff

`git diff treant/03-dead_theorems..treant/04-speedup_trials`: 752 files, 2,363 deletions, 2,187 insertions. The most edited files are `NavierStokes/PulseCone.lean` (121 changed lines), `Euler/EulerProof.lean` (102), `NavierStokes/TailCone.lean` (99), `NavierStokes/OutgoingEntranceCone.lean` (78) and `NavierStokes/BasePhaseGeometry.lean` (54).

## Where this sits

Previous stage: `treant/03-dead_theorems`. Next stage: `treant/05-modularize`. Whole run: [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## The project's README

[The project's own README](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
