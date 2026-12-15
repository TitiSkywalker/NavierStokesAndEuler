# Proof rewrite run on the new performance tree

This branch is the proof-rewrite result on top of the final performance run,
`treant/10-instances` (50.18T instructions, 514,384 lines, 25.85 MB). It applies
the current Treant rewrite pipeline. It is a size/readability pass; instruction
cost was not re-measured for this tree.

`simp_hoist` is retired and is not part of this pipeline. `dead_haves` is folded
into `proof_rules`. `proof_rules` uses its stable `rules` engine in this run.

## Result

| tree | lines | source size |
|---|---|---|
| `treant/10-instances` (start) | 514,384 | 25.85 MB |
| **this branch** | **483,677 (−5.97%)** | **24.81 MB (−4.02%)** |

The final tree builds green (`lake build`, 11,337 jobs). Every pipeline step's
own build gate is green.

## Pipeline

The new pipeline (8 steps, 24,515 s) was run on a copy of `treant/10-instances`
with `line = "rewrite"`. Each step's patch and report are under
[`experiments/treant-rewrite/`](experiments/treant-rewrite/); `summary.md` there
is the run summary.

| # | step | files | lines −/+ | wall |
|---|---|---|---:|---:|
| 1 | library_dups | 118 | 358 / 215 | 1,062 s |
| 2 | alias_merge | 18 | 157 / 42 | 2,727 s |
| 3 | collapse | 972 | 55,903 / 42,548 | 4,480 s |
| 4 | have_elim | 1,767 | 56,708 / 39,468 | 1,641 s |
| 5 | local_rewrites | 244 | 1,438 / 581 | 5,747 s |
| 6 | proof_rules | 295 | 2,494 / 2,702 | 187 s |
| 7 | text_rules | 2,139 | 77,456 / 77,836 | 7,093 s |
| 8 | proof_mutation | 730 | 2,799 / 3,122 | 1,578 s |

`proof_mutation` kept 3,546 targets in 730 files: `rw→simp only` 615,
`exact→apply` 195, `have→have by apply` 47, `nlinarith only` 116,
`nlinarith→linarith` 75. `text_rules` accepted 2,139 files (192 restored by the
build gate); 1,767 files were shrunk by `have_elim`, 972 by `collapse`.

The previous proof-rewrite experiment on the older stage-09 performance tree is
preserved in the repository history and is superseded by this branch.
