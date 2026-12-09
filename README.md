# Proof rewrite run: how this tree's proofs were rewritten

> **This is the proof-rewrite experiment, independent of the performance run.** It starts from the performance
> run's final tree (`treant/09-instances`, 50.33T instructions, −25.00% against `f9e8bc5`) and applies only the
> *rewrite* line: ten operations that shorten and canonicalize proofs. It claims no compile-cost saving.
> The performance run is documented separately, in [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).

## Result

**The rewritten tree is 6.5% smaller — 528,077 → 493,800 lines, 25.87 → 24.55 MB over the same 2,572 files — with
every statement and every kept theorem's axioms unchanged. It is not cheaper to compile: +0.78% instructions,
50.33T → 50.72T.**

| tree | lines | source size | instructions | peak RSS mean | p99 | max | sum |
|---|---|---|---|---|---|---|---|
| `treant/09-instances` (start) | 528,077 | 25.87 MB | 50.33T | 2.08 GiB | 3.97 GiB | 6.48 GiB | 5,342 GiB |
| **`treant/10-rewrite`** | **493,800 (−6.5%)** | **24.55 MB (−5.1%)** | **50.72T (+0.78%)** | 2.08 GiB | 3.96 GiB | 6.48 GiB | 5,343 GiB |

The rewrite line is a size and canonical-form step, not a speed step. 1,392 of the 2,572 modules got more expensive
and 1,180 got cheaper; no import line changed, so the whole delta is elaboration. The largest rises are
`NavierStokes.NominalProfile` (55.8G → 90.9G), `NavierStokes.ActualParticularDynamics` (255.3G → 284.1G) and
`NavierStokes.BasePhaseGeometry` (61.0G → 88.6G); the largest falls are `Euler.EulerProof` (1,211.8G → 1,152.3G),
`Euler.MildTopWord` (92.0G → 39.4G) and `NavierStokes.CorrectionInitialization` (294.5G → 244.1G). Several
operations rewrite proofs into forms that are shorter to read but not cheaper to elaborate.

**How it is measured.** The performance run's deterministic cost: every module re-elaborated alone, one thread,
`lean -j1 -DElab.async=false` with the tree's own lakefile options under `perf stat -e instructions:u`; peak RSS from
`wait4`. Both trees were measured back to back on the same machine; no module failed under synchronous elaboration.

## The operations

Ten operations ran, in this order. Line counts are gross removals/insertions across the touched files, so their sum
exceeds the net −34,277 lines: a re-rendered proof often replaces a multi-line block.

| operation | what it does | edits | lines −/+ | wall |
|---|---|---|---|---|
| library_dups | a theorem a library constant already proves: delete it and redirect its uses, or re-prove it with the library term | 115 edits in 123 files (15 deleted, 100 re-proved, 130 rejected) | 397 / 238 | 2,030 s |
| alias_merge | pass-through wrapper theorems and duplicate statements replaced by their target, then deleted | 18 files | 157 / 42 | 645 s |
| collapse | a single-use file-local lemma moved into its one caller, then the new `have` eliminated | 953 files (1 restored) | 53,668 / 40,743 | 3,437 s |
| dead_haves | `have`/`let` that the final proof term never uses, deleted | 56 haves in 38 files | 72 / 0 | 635 s |
| have_elim | a single-use `have` substituted at its use as a term, typed forms first, each variant Lean-checked | 1,740 files (1 restored) | 55,016 / 38,245 | 1,226 s |
| local_rewrites | local body edits: inline single-use haves, drop unused ones, fold a `calc` into one `rw`, close a subtree with one tactic, golf | 1,210 files (69 restored) | 11,603 / 6,212 | 3,981 s |
| proof_rules | every tactic proof re-rendered from its proof tree in canonical form | 292 files, 3,412 theorems (0 restored) | 2,199 / 2,574 | 446 s |
| simp_hoist | a lemma repeated in many non-`only` `simp` lists becomes `attribute [local simp] L` | 103 files | 641 / 1,048 | 1,042 s |
| text_rules | Lean-checked textual proof rules over whole files | 2,112 files (184 restored) | 67,570 / 67,622 | 9,296 s |
| proof_mutation | expensive tactic calls profiled in heartbeats, cheaper equivalents tried under `first`, the branch that ran kept | 3,498 targets in 733 files: rw→simp only 619, exact→apply 195, have-by-apply 44, nlinarith only 110, nlinarith→linarith 74 | 2,723 / 3,045 | 1,236 s |

`proof_rules` rewrote only the 292 files whose proofs the earlier operations had changed; its rules fired 10,708 times
(`CollapseCombinators`), 1,134 (`FactorCommonPrefix`), 79 (`MergeSteps`) and 51 (`InlineHave`).

The 69 and 184 restores in `local_rewrites` and `text_rules` are candidates the per-file checker accepted and the
whole-project build rejected (cross-file interaction); the gate reverted them, so they are not in the tree. Every
operation ended with the build gate green, in the order above, 23,974 s (6 h 40 m) in total.

## Verification

- **Build.** The final tree builds green (`lake build`, exit 0).
- **Statement guard.** After every operation, the four comparator theorems' elaborated statements are byte-identical
  to the start tree: `NavierStokes.Comparator.navier_stokes_breakdown_R3`,
  `NavierStokes.Comparator.navier_stokes_breakdown_periodic`, `Euler.euler_breakdown_R3`,
  `Euler.exists_compact_smooth_euler_singularity`. No operation was undone for a statement or axiom change.
- **Axioms.** `#print axioms` of those four theorems, run on both trees, is identical. The `sorryAx` seen when the
  same names are read from `ComparatorChallenges/{NavierStokes,Euler}` is pre-existing: those challenge files declare
  their own `sorry`-proved copies, and the start tree shows exactly the same.
- **Scope.** 2,314 of the 2,572 files changed; no file added or removed; no import line added, removed or changed.

## Reproduce

The run's configuration, per-step reports and patches, and the measurement tables are in
[`experiments/treant-rewrite/`](experiments/treant-rewrite/): `run.toml`, `NN-<step>/{report.json,summary.md,changes.patch.gz}`
and the `det_cost.py` output for both trees. The operations were run one per `treant optimize --step` invocation on a
copy of `treant/09-instances`; apply the patches in order to a checkout of that branch to reproduce the tree:

```
for p in experiments/treant-rewrite/0*/changes.patch.gz; do gzip -dc "$p" | git apply --whitespace=nowarn; done
```

## Where this sits

This branch is **not a stage of the performance run** and does not extend it. It is a second, independent experiment
that takes the performance run's final tree as its input; the performance run's result (50.33T, −25.00%) is unchanged
and is documented in [the default branch's README](https://github.com/TitiSkywalker/NavierStokesAndEuler/blob/main/README.md).
Previous tree: `treant/09-instances`.

## The project's README

The project's original README is [here](https://github.com/anthropics/NavierStokesAndEuler/blob/main/README.md).
