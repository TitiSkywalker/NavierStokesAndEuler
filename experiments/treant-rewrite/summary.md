# treant optimize

- project: `/data/liguchan/Lean/work/ns-perf-final`
- work dir: `/data/liguchan/Lean/Treant/local/ns_newpipeline_work`
- treant-rs 0.1.0, config df02ac722a51

| # | step | outcome | files | lines −/+ | builds | wall | summary | patch |
|---|---|---|---|---|---|---|---|---|
| 1 | library_dups | ok | 118 | −358/+215 | 2 | 1062s | 28581 candidates: hit 1790, miss 3100, trivial 1144, timeout 22490, skipped 57; hits: specialized 157, iff_direction 14, permuted 3, exact 4, side_goal 416, instance 1196; quality 35, more general 588, glue 76, hom wrappers 1, needing an import 0; 22490/28524 timeouts: raise --probe-heartbeats (now 5000) or use --probe-escalate; /data/liguchan/Lean/Treant/local/ns_newpipeline_work/.lake/treant/library_dups/hits.jsonl; 1790 hits: deleted 13, re-proved 97, rejected 102, restored 0, skipped 1578; /data/liguchan/Lean/Treant/local/ns_newpipeline_work/.lake/treant/library_dups/replaced.jsonl | [01-library_dups/changes.patch](01-library_dups/changes.patch) |
| 2 | alias_merge | ok | 18 | −157/+42 | 1 | 2727s | 18/2572 files shrunk, code chars 18725539 -> 18722030 (0 restored by the build) | [02-alias_merge/changes.patch](02-alias_merge/changes.patch) |
| 3 | collapse | ok | 972 | −55903/+42548 | 2 | 4480s | 972/2572 files shrunk, code chars 18722030 -> 18500247 (1 restored by the build) | [03-collapse/changes.patch](03-collapse/changes.patch) |
| 4 | have_elim | ok | 1767 | −56708/+39468 | 2 | 1641s | 1767/2572 files shrunk, code chars 18500247 -> 18378917 (1 restored by the build) | [04-have_elim/changes.patch](04-have_elim/changes.patch) |
| 5 | local_rewrites | ok | 244 | −1438/+581 | 1 | 5747s | 244/2572 files shrunk, code chars 18378917 -> 18352640 (0 restored by the build) | [05-local_rewrites/changes.patch](05-local_rewrites/changes.patch) |
| 6 | proof_rules | ok | 295 | −2494/+2702 | 2 | 187s | 294 files rewritten (3473 theorems changed, 0 files restored) | [06-proof_rules/changes.patch](06-proof_rules/changes.patch) |
| 7 | text_rules | ok | 2139 | −77456/+77836 | 20 | 7093s | 2139/2572 files shrunk, code chars 18366570 -> 17735102 (192 restored by the build) | [07-text_rules/changes.patch](07-text_rules/changes.patch) |
| 8 | proof_mutation | ok | 730 | −2799/+3122 | 2 | 1578s | 3546 targets, 730 files changed, 0 restored; kept by operator: rw→simp only: 615, exact→apply: 195, have→have by apply: 47, nlinarith→nlinarith only: 116, nlinarith→linarith: 75; candidates: /data/liguchan/Lean/Treant/local/ns_newpipeline_work/.lake/treant/proof_mutation/candidates.jsonl | [08-proof_mutation/changes.patch](08-proof_mutation/changes.patch) |

8/8 steps run, 0 failed.
Apply the patches in order with `git apply` on the original project to reproduce the result.
