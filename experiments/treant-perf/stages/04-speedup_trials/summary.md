# treant optimize

- project: `/data/liguchan/Lean/projects/NavierStokesAndEuler-fork`
- work dir: `/data/liguchan/Lean/Treant/local/ns-e2e3/work`
- treant-rs 0.1.0, config ba95b07c43ee

| # | step | outcome | files | lines −/+ | builds | wall | summary | patch |
|---|---|---|---|---|---|---|---|---|
| 1 | speedup_trials | ok | 752 | −2363/+2187 | 3 | 3096s | 42069 candidates, 36066 screened out, 42069 tried, 2202 kept in 752 files (0 restored); by operator: drop-simp-arg: 39425 tried/3392 compiled/789 kept, nlinarith-linarith: 2082 tried/1280 compiled/1273 kept, simpa-term: 562 tried/281 compiled/140 kept; 1 files over the per-file budget (468 candidates skipped); /data/liguchan/Lean/Treant/local/ns-e2e3/work/.lake/treant/speedup/kept.jsonl | [01-speedup_trials/changes.patch](01-speedup_trials/changes.patch) |

1/1 steps run, 0 failed.
Apply the patches in order with `git apply` on the original project to reproduce the result.
