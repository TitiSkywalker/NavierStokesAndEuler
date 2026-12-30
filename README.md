# NavierStokesAndEuler — Treant performance through 09-instances

This run uses modularization with `proofs_in_public = "all"`. Each row covers all measured modules after the stage passed its Lake build.

| Stage | Modules | User instructions | Mean peak RSS (GiB) | p99 peak RSS (GiB) | Build (GiB) |
|---|---:|---:|---:|---:|---:|
| 04-modularize | 2,585 | 50,782,024,824,264 | 2.054 | 3.782 | 7.20 |
| 05-privatize | 2,585 | 50,782,947,090,042 | 2.063 | 3.797 | 7.16 |
| 06-merge | 2,572 | 50,727,708,759,608 | 2.068 | 3.799 | 7.17 |
| 07-imports | 2,572 | 50,674,775,764,140 | 2.064 | 3.823 | 7.13 |
| 08-dead_modules | 2,572 | 50,673,647,065,027 | 2.055 | 3.788 | 7.13 |
| 09-instances | 2,572 | 50,548,735,819,824 | 2.058 | 3.804 | 7.13 |

Measurements use `det_cost --async`, one Lean thread per module, and `perf instructions:u`. RSS is the peak for each module. Disk includes the allocated Lean library and IR build directories, including linked artifacts.
