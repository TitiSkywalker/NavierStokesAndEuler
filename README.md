# Treant on this project: two independent runs

> Treant is an optimizer for Lean projects. This fork holds **two separate experiments** on this project, documented
> independently below:
>
> 1. **Performance optimization** (2026-12-15 nine-stage run, from `f9e8bc5`) — makes the build cheaper to
>    elaborate: −25.23% instructions, −45.7% peak RSS. The performance line has nine stages; `kernel` is no longer
>    in it.
> 2. **Proof rewrite** (branch `treant/10-rewrite`, new run) — shortens and canonicalizes proofs on the final
>    performance tree. It is a size step, not a speed step: −5.97% source lines, −4.02% source size; its instruction
>    cost was not remeasured.
>
> The rewrite takes the final performance tree as its input. Every number in section 1 is instructions retired by
> Lean's own elaboration, measured module by module, so it does not depend on machine load; section 2 reports source
> lines and source size.

## 1. Performance optimization (2026-12-15 nine-stage run)

> Performance branches: `treant/01-dead_commands`, `treant/02-dead_theorems`, `treant/03-speedup_trials`,
> `treant/04-modularize`, `treant/05-privatize`, `treant/06-merge`, `treant/07-imports`,
> `treant/08-dead_modules`, `treant/09-instances`. `treant/10-instances` carries the same source tree as
> `treant/09-instances` (only its README differs); the new rewrite branch is its child.
>
> Starts from `f9e8bc5`; the stages run as `dead_commands → dead_theorems → speedup_trials → modularize →
> privatize → merge → imports → dead_modules → instances`. `kernel` is no longer in the performance line.

### Result

**The optimized tree needs 25.23% fewer instructions and 45.7% less mean peak RSS to elaborate than `f9e8bc5`, with the same root statements and base axioms.**

| tree | instructions | peak RSS mean | peak RSS p99 | peak RSS max | build disk |
|---|---|---|---|---|---|
| `f9e8bc5` (base) | 67.11T | 3.72 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| **final (2026-12-14 rerun)** | **50.18T (−25.23%)** | **2.02 GiB (−45.7%)** | **3.82 GiB (−45.0%)** | **4.04 GiB (−42.4%)** | **7.32 GB (−23.5%)** |

Import loading falls 16.16T → 12.93T (−20.0%) and elaboration 48.02T → 37.23T (−22.47%). Peak RSS is the largest peak resident set of a single module, averaged over the modules the two trees share; aggregated RSS is the sum of every module's peak, each compiled alone. Aggregated RSS falls from 9,563 to 5,216 GiB (−45.5%).

**How it is measured.** Each module is re-elaborated alone, on one thread, with synchronous elaboration (`lean -j1 -DElab.async=false` plus the lakefile options) against the tree's own compiled files, under `perf stat -e instructions:u`; peak RSS is that run's kernel-reported maximum (`wait4`). Three Euler modules failed under synchronous elaboration in the base tree (`PacketJoinedResidualFields`, `PacketResidualTailActual`, `PacketSourceResidualFields`); they elaborate after the dead-code stages and are excluded from every total for like-for-like comparison. The final build gate is green (11,337 jobs); the statement guard passes for all four kept declarations.

### What was optimized

Nine operations ran; `kernel` is no longer in the performance line.

| operation | what it does | edits | instructions | peak RSS mean | p99 | max | build disk |
|---|---|---|---|---|---|---|---|
| dead_commands | deletes inert commands (`#check`, `example`, …) | none outside the roots | 64.49T (−3.90%) | 3.73 GiB | 6.94 GiB | 7.02 GiB | 9.57 GB |
| dead_theorems | deletes theorems and defs nothing kept reaches | 11,253 in 1,413 files | 55.31T (−14.24%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB |
| speedup_trials | drops `simp` arguments that do not change the goal, `simpa` → term, `nlinarith` → `linarith`, kept only if the file gets measurably cheaper | 2,202 edits in 752 files | 53.60T (−3.09%) | 3.70 GiB | 6.86 GiB | 6.91 GiB | 9.28 GB |
| modularize | turns `NavierStokes` and `Euler` into `module` files, each listing the imports it uses | 2,581 files, 5 repair edits | 50.67T (−5.45%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.52 GB |
| privatize | marks declarations private when no other module uses them; build-gated, kept declarations excluded | 40 marks in 27 files | 50.67T (+0.00%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.51 GB |
| merge | folds thin wrapper modules into what they wrap | 13 wrappers, 64 files | 50.62T (−0.10%) | 2.07 GiB | 3.82 GiB | 6.50 GiB | 7.53 GB |
| imports | gives each file the exact set of imported modules it uses | 29,020 edits in 1,765 files (654 reverted) | 50.24T (−0.76%) | 2.03 GiB | 3.81 GiB | 4.02 GiB | 7.35 GB |
| dead_modules | deletes what the import edits orphaned | 0 of 2,572 modules | 50.24T (+0.00%) | 2.03 GiB | 3.81 GiB | 4.02 GiB | 7.35 GB |
| instances | adds shortcut instances for slow, repeated typeclass searches | 2 shortcuts in 2 files | 50.18T (−0.12%) | 2.03 GiB | 3.82 GiB | 4.04 GiB | 7.32 GB |
| **whole tree, after the rerun** |  |  | **50.18T (−25.23%)** | **2.02 GiB (−45.7%)** | **3.82 GiB (−45.0%)** | **4.04 GiB (−42.4%)** | **7.32 GB (−23.5%)** |

The dominant operations are `dead_theorems` (−14.24%), `modularize` (−5.45%) and `speedup_trials` (−3.09%). `privatize` is neutral in instructions (40 declarations marked in 27 modules), `merge` folds 13 wrappers, and `dead_modules` after imports finds nothing.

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

## 2. Proof rewrite (new pipeline)

> Starts from the final performance tree — the source tree of `treant/10-instances`, which is identical to
> `treant/09-instances` — and applies the current eight-operation rewrite pipeline:
> `library_dups → alias_merge → collapse → have_elim → local_rewrites → proof_rules → text_rules → proof_mutation`.
> Branch `treant/10-rewrite` carries the tree; its README and artifacts are
> [here](https://github.com/TitiSkywalker/NavierStokesAndEuler/tree/treant/10-rewrite).

### Result

**483,677 raw source lines, 24.81 MB (from 514,384 lines and 25.85 MB): −5.97% lines, −4.02% source size. The final
tree builds green, and the four comparator theorems' statements and axioms match the start tree. Compile cost was not
remeasured for this tree.**

| tree | lines | source size |
|---|---|---|
| `treant/10-instances` (start) | 514,384 | 25.85 MB |
| **`treant/10-rewrite`** | **483,677 (−5.97%)** | **24.81 MB (−4.02%)** |

The rewrite line is a size and canonical-form step, not a speed step. The earlier rewrite run measured a small
instruction regression, so this tree makes no instruction-cost claim; its cost was not remeasured.

### What was rewritten

Eight operations ran once each, 24,515 s (6 h 48 m) in total. `simp_hoist` is retired, and `dead_haves` is folded
into `proof_rules`. `proof_rules` used its stable `rules` engine in this run.

| operation | what it does | edits | wall |
|---|---|---|---|
| library_dups | a theorem a library constant already proves: delete it and redirect its uses, or re-prove it with the library term | 118 files; 1,790 hits (13 deleted, 97 re-proved, 102 rejected, 1,578 skipped) | 1,062 s |
| alias_merge | pass-through wrapper theorems and duplicate statements replaced by their target, then deleted | 18 files | 2,727 s |
| collapse | a single-use file-local lemma moved into its one caller, then the new `have` eliminated | 972 files | 4,480 s |
| have_elim | a single-use `have` substituted at its use as a term, typed forms first, each variant Lean-checked | 1,767 files | 1,641 s |
| local_rewrites | local body edits: inline single-use haves, drop unused ones, fold a `calc` into one `rw`, close a subtree with one tactic, golf | 244 files | 5,747 s |
| proof_rules | every tactic proof re-rendered from its proof tree in canonical form | 294 files, 3,473 theorems | 187 s |
| text_rules | Lean-checked textual proof rules over whole files | 2,139 files | 7,093 s |
| proof_mutation | expensive tactic calls profiled in heartbeats, cheaper equivalents tried under `first`, the branch that ran kept | 3,546 targets in 730 files | 1,578 s |

`text_rules` finished 2,139 files, of which the whole-project build gate restored 192; `local_rewrites` had no
restores. `proof_mutation` kept `rw→simp only` 615, `exact→apply` 195, `have→have by apply` 47,
`nlinarith→nlinarith only` 116 and `nlinarith→linarith` 75 targets.

### Verification

- **Build.** All eight stages passed their gates; the final tree builds green (`lake build`, 11,337 jobs).
- **Statements and axioms.** For the four comparator theorems, `#check` output and `#print axioms` output on the
  final tree are identical to the start tree. No statement or axiom changed.
- **Scope.** 2,370 of the 2,572 files changed; no file was added or removed; no import line was added, removed or
  changed.

### Reproduce

The run's summary, per-step reports and patches are in
[`experiments/treant-rewrite/`](https://github.com/TitiSkywalker/NavierStokesAndEuler/tree/treant/10-rewrite/experiments/treant-rewrite).
The operations were run on a copy of `treant/10-instances`; apply the patches in order to reproduce the tree:

```
for p in experiments/treant-rewrite/0*/changes.patch.gz; do gzip -dc "$p" | git apply --whitespace=nowarn; done
```

### Where this sits

This run is **not a stage of the performance run** and does not extend its instruction result: the performance final
source tree (`treant/09-instances`, also carried by `treant/10-instances`) keeps its 50.18T (−25.23%) result
unchanged. `treant/10-rewrite` is a second, independent experiment that takes that final tree as its input.

The earlier rewrite run on the historical pre-2026-12-15 `treant/09-instances` (493,800 lines, 24.55 MB) is
superseded by this branch and preserved at tag `archive/treant-10-rewrite-20261216` and branch
`backup/treant-10-rewrite-20261216`.

## The project's README

The project's original README is [here](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).

## License

This fork is licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)), the license of the upstream project. The modifications made in this fork are Copyright 2026 Guchan Li and are released under the same license; [NOTICE](NOTICE) keeps the upstream copyright and attribution notices and describes the modifications.
