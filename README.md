# Treant performance — 04-modularize

This run uses modularization with `proofs_in_public = "all"`. Each row covers all measured modules after the stage passed its Lake build.

| Stage | Modules | User instructions | Mean peak RSS (GiB) | p99 peak RSS (GiB) | Build (GiB) |
|---|---:|---:|---:|---:|---:|
| 04-modularize | 2,585 | 50,782,024,824,264 | 2.054 | 3.782 | 7.20 |

Measurements use `det_cost --async`, one Lean thread per module, and `perf instructions:u`. RSS is the peak for each module. Disk includes the allocated Lean library and IR build directories, including linked artifacts.
