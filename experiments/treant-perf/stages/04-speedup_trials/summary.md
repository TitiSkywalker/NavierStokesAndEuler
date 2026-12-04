# treant optimize

- project: `/data/liguchan/Lean/projects/NavierStokesAndEuler-fork`
- work dir: `/data/liguchan/Lean/Treant/local/ns-e2e2/work`
- treant-rs 0.1.0, config 9b12ad75fb98

| # | step | outcome | files | lines −/+ | builds | wall | summary | patch |
|---|---|---|---|---|---|---|---|---|
| 1 | speedup_trials | ok | 684 | −2142/+2001 | 3 | 3515s | 42069 candidates, 36066 screened out, 42069 tried, 2016 kept in 684 files (0 restored); by operator: drop-simp-arg: 39425 tried/3388 compiled/642 kept, nlinarith-linarith: 2082 tried/1267 compiled/1258 kept, simpa-term: 562 tried/281 compiled/116 kept; 1 files over the per-file budget (485 candidates skipped); /data/liguchan/Lean/Treant/local/ns-e2e2/work/.lake/treant/speedup/kept.jsonl | [01-speedup_trials/changes.patch](01-speedup_trials/changes.patch) |

1/1 steps run, 0 failed.
Apply the patches in order with `git apply` on the original project to reproduce the result.
