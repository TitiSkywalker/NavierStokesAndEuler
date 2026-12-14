# Treant on this project: two independent runs

> Treant is an optimizer for Lean projects. This fork holds **two separate experiments** on this project, documented
> independently below:
>
> 1. **Performance optimization** (2026-12-14 rerun on the stage-04 tree, from `f9e8bc5`) — makes the build cheaper to
>    elaborate: −25.23% instructions, −45.7% peak RSS. Stages 01–04 are the earlier run's tree; the new stages start at
>    `modularize` on the stage-04 tree and skip `kernel`.
> 2. **Proof rewrite** (branch `treant/10-rewrite`, earlier run) — shortens and canonicalizes proofs on the earlier
>    performance run's final tree. It is a size step, not a speed step: −6.5% source lines, +0.78% instructions.
>
> The second run takes the earlier performance tree as its input and was not remeasured after the 2026-12-14 rerun. Every
> number in both sections is instructions retired by Lean's own elaboration, measured module by module, so it does
> not depend on machine load.

## 1. Performance optimization (2026-12-14 rerun)

> Performance branches: `treant/05-modularize`, `treant/06-privatize`, `treant/07-merge`, `treant/08-imports`,
> `treant/09-dead_modules`, `treant/10-instances`. The rewrite branch `treant/10-rewrite` is the earlier, independent
> rewrite run and was not remeasured.
>
> Starts from `f9e8bc5`; stages 01–04 (dead code and `speedup_trials`) are the earlier run's tree. The rerun starts with
> `modularize` (green in 1,084s at 128 workers; the resulting source is identical to the earlier modularize tree), then
> applies `privatize`, `merge`, `imports`, a second `dead_modules`, and `instances`. `kernel` is skipped.

### Result

**The optimized tree needs 25.23% fewer instructions and 45.7% less mean peak RSS to elaborate than `f9e8bc5`, with the same root statements and base axioms.**

| tree | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| **final (2026-12-14 rerun)** | **50.18T (−25.23%)** | **2.02 GiB (−45.7%)** | **3.82 GiB (−45.0%)** | **4.04 GiB (−42.4%)** | **7.32 GB (−23.5%)** |

Import loading falls 16.16T → 12.93T (−20.0%) and elaboration 48.02T → 37.23T (−22.47%). Peak RSS is the largest peak resident set of a single module, averaged over the modules the two trees share; aggregated RSS is the sum of every module's peak, each compiled alone. Aggregated RSS falls from 9,563 to 5,216 GiB (−45.5%).

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile options) against the tree's own compiled files, under `perf stat -e instructions:u`; peak RSS is that run's kernel-reported maximum (`wait4`). Three Euler modules failed under synchronous elaboration in the base tree (`PacketJoinedResidualFields`, `PacketResidualTailActual`, `PacketSourceResidualFields`); they elaborate after the dead-code stages and are excluded from every total for like-for-like comparison. The final build gate is green (11,337 jobs); the statement guard passes for all four kept declarations.

### What was optimized

Ten operations ran; `kernel` was skipped.

| operation | what it does | edits | instructions | peak RSS mean | p99 | max | build disk |
|---|---|---|---|---|---|---|---|
| dead_modules | deletes modules no root reaches | 74 modules, 26,013 lines | 64.48T (−3.91%) | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| dead_commands | deletes inert commands (`#check`, `example`, …) | none outside the roots | 64.49T (+0.00%) | 3.73 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| dead_theorems | deletes theorems and defs nothing kept reaches | 11,253 in 1,413 files | 55.31T (−14.24%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB |
| speedup_trials | drops `simp` arguments that do not change the goal, `simpa` → term, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper | 2,202 edits in 752 files | 53.60T (−3.09%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB |
| modularize | turns `NavierStokes` and `Euler` into `module` files, each listing the imports it uses | 2,581 files, 5 repair edits | 50.67T (−5.45%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.52 GB |
| privatize | marks declarations private when no other module uses them; build-gated, kept declarations excluded | 40 marks in 27 files | 50.67T (+0.00%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.51 GB |
| merge | folds thin wrapper modules into what they wrap | 13 wrappers, 64 files | 50.62T (−0.10%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.53 GB |
| imports | gives each file the exact set of imported modules it uses | 29,020 edits in 1,765 files (654 reverted) | 50.24T (−0.76%) | 2.03 GiB | 3.81 GiB | 4.02 GiB | 7.35 GB |
| dead_modules (second pass) | deletes what the import edits orphaned | 0 of 2,572 modules | 50.24T (+0.00%) | 2.03 GiB | 3.81 GiB | 4.02 GiB | 7.35 GB |
| instances | adds shortcut instances for slow, repeated typeclass searches | 2 shortcuts in 2 files | 50.18T (−0.12%) | 2.03 GiB | 3.82 GiB | 4.04 GiB | 7.32 GB |
| **whole tree, after the rerun** |  |  | **50.18T (−25.23%)** | **2.02 GiB (−45.7%)** | **3.82 GiB (−45.0%)** | **4.04 GiB (−42.4%)** | **7.32 GB (−23.5%)** |

The dominant operation is still `dead_theorems` (−14.24%), then `modularize` (−5.45%), `dead_modules` (−3.91%) and `speedup_trials` (−3.09%). New in this rerun: `privatize` is neutral in instructions (40 declarations marked in 27 modules), `merge` folds 13 wrappers, and the second `dead_modules` finds nothing.

### Verification

- **Build gate.** Every stage's build gate is green; final `lake build` is 11,350 jobs, 0 errors.
- **Statement guard.** The four comparator theorems' statements are byte-equal to base: `NavierStokes.Comparator.navier_stokes_breakdown_R3`, `NavierStokes.Comparator.navier_stokes_breakdown_periodic`, `Euler.euler_breakdown_R3`, `Euler.exists_compact_smooth_euler_singularity`.
- **Axioms.** `[propext, Classical.choice, Quot.sound]`, unchanged.
- **`sorry`.** Four warnings, all in `ComparatorChallenges/` (`Euler.lean` 197, 282; `NavierStokes.lean` 384, 391), exactly as in base.
- **Size.** 2,659 → 2,572 modules; 2,581 library files became `module` files.

### Per module

2,572 modules are common to both trees. The largest drops are `Euler.EulerProof` (1,726.7G → 1,246.3G, −27.8%), `NavierStokes.ActualReferenceRebase` (314.2G → 79.1G, −74.8%), `NavierStokes.ShapedWaitBounds` (194.8G → 36.5G, −81.3%), `NavierStokes.CorrectionStep` (288.2G → 144.1G, −50.0%), `NavierStokes.ActivationCone` (203.5G → 63.3G, −68.9%) and `NavierStokes.BasePhaseGeometry` (163.7G → 62.6G, −61.8%). The largest rises are `NavierStokes.RadialAlias` (12.9G → 61.4G, +374.5%), `NavierStokes.AxisProfile` (14.0G → 50.3G, +260.6%) and `NavierStokes.ClosedIntervalCk` (20.9G → 44.5G, +113.5%); they are modules whose import shape changed after the dead-code and merge stages.

### Reproduce

The rerun's config, stage logs, reports and det tables are in `local/ns-rerun/` in the Treant checkout; the stage-04 input tree is `local/ns-fork-naive/base`. Measure with `python -m scripts.det_cost run <tree> <prefix> -w <cores>` and compare with `compare <base prefix> <prefix>`.

## 2. Proof rewrite (independent run)

> Starts from the earlier performance run's final tree (`treant/09-instances`) and applies only the rewrite line: ten operations
> that shorten and canonicalize proofs. Branch `treant/10-rewrite` carries the tree; its README and artifacts are
> [here](https://github.com/TitiSkywalker/NavierStokesAndEuler/tree/treant/10-rewrite).

### Result

**The rewritten tree is 6.5% smaller — 528,077 → 493,800 raw source lines, 25.87 → 24.55 MB over the same 2,572 files —
with every statement and every kept theorem's axioms unchanged. It is not cheaper to compile: +0.78% instructions,
50.33T → 50.72T.**

| tree | lines | source size | instructions | peak RSS mean | p99 | max | sum |
|---|---|---|---|---|---|---|---|
| `treant/09-instances` (start) | 528,077 | 25.87 MB | 50.33T | 2.08 GiB | 3.97 GiB | 6.48 GiB | 5,342 GiB |
| **`treant/10-rewrite`** | **493,800 (−6.5%)** | **24.55 MB (−5.1%)** | **50.72T (+0.78%)** | 2.08 GiB | 3.96 GiB | 6.48 GiB | 5,343 GiB |

The rewrite line is a size and canonical-form step, not a speed step: it makes no compile-cost claim, and this run
measured a small regression. 1,392 of the 2,572 modules got more expensive and 1,180 got cheaper; no import line
changed, so the whole delta is elaboration. The largest rises are `NavierStokes.NominalProfile` (55.8G → 90.9G),
`NavierStokes.ActualParticularDynamics` (255.3G → 284.1G) and `NavierStokes.BasePhaseGeometry` (61.0G → 88.6G); the
largest falls are `Euler.EulerProof` (1,211.8G → 1,152.3G), `Euler.MildTopWord` (92.0G → 39.4G) and
`NavierStokes.CorrectionInitialization` (294.5G → 244.1G). Several operations rewrite proofs into forms that are
shorter to read but not cheaper to elaborate.

Measured with the same deterministic cost as section 1 (every module alone, one thread, `lean -j1
-DElab.async=false`, `perf stat -e instructions:u`, peak RSS from `wait4`), both trees back to back; no module failed
under synchronous elaboration.

### What was rewritten

Ten operations ran, one per `treant optimize --step` invocation, 23,974 s (6 h 40 m) in total. Line counts are gross
removals/insertions across the touched files, so their sum exceeds the net −34,277 lines: a re-rendered proof often
replaces a multi-line block.

| operation | what it does | edits | wall |
|---|---|---|---|
| library_dups | a theorem a library constant already proves: delete it and redirect its uses, or re-prove it with the library term | 115 edits in 123 files (15 deleted, 100 re-proved) | 2,030 s |
| alias_merge | pass-through wrapper theorems and duplicate statements replaced by their target, then deleted | 18 files | 645 s |
| collapse | a single-use file-local lemma moved into its one caller, then the new `have` eliminated | 953 files | 3,437 s |
| dead_haves | `have`/`let` that the final proof term never uses, deleted | 56 haves in 38 files | 635 s |
| have_elim | a single-use `have` substituted at its use as a term, typed forms first, each variant Lean-checked | 1,740 files | 1,226 s |
| local_rewrites | local body edits: inline single-use haves, drop unused ones, fold a `calc` into one `rw`, close a subtree with one tactic, golf | 1,210 files | 3,981 s |
| proof_rules | every tactic proof re-rendered from its proof tree in canonical form | 292 files, 3,412 theorems | 446 s |
| simp_hoist | a lemma repeated in many non-`only` `simp` lists becomes `attribute [local simp] L` | 103 files | 1,042 s |
| text_rules | Lean-checked textual proof rules over whole files | 2,112 files | 9,296 s |
| proof_mutation | expensive tactic calls profiled in heartbeats, cheaper equivalents tried under `first`, the branch that ran kept | 3,498 targets in 733 files | 1,236 s |

The 69 and 184 restores in `local_rewrites` and `text_rules` are candidates the per-file checker accepted and the
whole-project build rejected (cross-file interaction); the gate reverted them, so they are not in the tree.

### Verification

- **Build.** The final tree builds green (`lake build`, exit 0).
- **Statement guard.** After every operation, the four comparator theorems' elaborated statements are byte-identical
  to the start tree; no operation was undone for a statement or axiom change.
- **Axioms.** `#print axioms` of those four theorems, run on both trees, is identical. The `sorryAx` seen when the
  same names are read from `ComparatorChallenges/{NavierStokes,Euler}` is pre-existing: those challenge files declare
  their own `sorry`-proved copies, and the start tree shows exactly the same.
- **Scope.** 2,314 of the 2,572 files changed; no file added or removed; no import line added, removed or changed.

### Reproduce

The run's configuration, per-step reports and patches, and both measurement tables are in
[`experiments/treant-rewrite/`](https://github.com/TitiSkywalker/NavierStokesAndEuler/tree/treant/10-rewrite/experiments/treant-rewrite).
The operations were run on a copy of `treant/09-instances`; apply the patches in order to reproduce the tree:

```
for p in experiments/treant-rewrite/0*/changes.patch.gz; do gzip -dc "$p" | git apply --whitespace=nowarn; done
```

### Where this sits

This run is **not a stage of the performance run** and does not extend it: the performance run ends at
`treant/09-instances` with its 50.33T (−25.00%) result unchanged; that branch is from the earlier run and is retained in history. `treant/10-rewrite` is a second, independent
experiment that takes that final tree as its input; `treant/10-rewrite`'s README documents it in full.

## The project's README

The project's original README is [here](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).

## License

This fork is licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)), the license of the upstream project. The modifications made in this fork are Copyright 2026 Guchan Li and are released under the same license; [NOTICE](NOTICE) keeps the upstream copyright and attribution notices and describes the modifications.
