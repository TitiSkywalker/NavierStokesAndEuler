#!/bin/bash
# verify.sh — round trip of the stage patches on a fresh f9e8bc5, from-scratch build, guard, axioms,
# sorry, size, det final, disk. Writes everything under meas/ and final/.
set -uo pipefail
E=/data/liguchan/Lean/Treant/local/ns-e2e3
P=/data/liguchan/Lean/projects/NavierStokesAndEuler-fork
S=/data/liguchan/Lean/Treant/scripts/e2e
PY=/data/liguchan/miniconda/envs/normal/bin/python
export TMPDIR=/data/liguchan/tmp XDG_CACHE_HOME=/data/liguchan/.cache PIP_CACHE_DIR=/data/liguchan/.cache/pip
M="NavierStokes.ComparatorSolution,Euler.Solution,ComparatorChallenges.NavierStokes,ComparatorChallenges.Euler"
K="NavierStokes.Comparator.navier_stokes_breakdown_R3,NavierStokes.Comparator.navier_stokes_breakdown_periodic,Euler.euler_breakdown_R3,Euler.exists_compact_smooth_euler_singularity"
RT=/data/liguchan/tmp/ns-e2e3-rt
# 1. round trip
$S/roundtrip.sh "$P" f9e8bc5 "$E/work" "$RT" > $E/meas/verify_roundtrip.log 2>&1
echo "roundtrip: $(tail -1 $E/meas/verify_roundtrip.log)"
# 2. fresh tree + build
rm -rf $E/final; mkdir -p $E/final
cp -a "$RT/tree" $E/final/tree
mkdir -p $E/final/tree/.lake
cp -a --reflink=auto $P/.lake/packages $E/final/tree/.lake/packages
( cd $E/final/tree && lake exe cache get > $E/meas/final_cache_get.log 2>&1 )
LEAN_NUM_THREADS=256 $S/build.sh $E/final/tree $E/meas/final_build NavierStokes Euler ComparatorChallenges > $E/meas/final_build.stdout 2>&1
cat $E/meas/final_build.summary
# 3. guard, axioms, count
$S/guard_check.sh $E/final/tree $E/meas/final_guard.txt "$M" "$K" > /dev/null 2>&1
diff $E/meas/base_guard.txt $E/meas/final_guard.txt > $E/meas/final_guard.diff 2>&1; echo "guard diff bytes=$(stat -c %s $E/meas/final_guard.diff)"
$E/axioms_pm.sh $E/final/tree $E/meas/final_axioms.txt "$M" "$K" > /dev/null 2>&1
$S/count.sh $E/final/tree > $E/meas/final_count.txt; cat $E/meas/final_count.txt
grep -c "declaration uses .sorry." $E/meas/final_build.log
grep "declaration uses .sorry." $E/meas/final_build.log | cut -d: -f1 | sort | uniq -c
# 4. det final
cd /data/liguchan/Lean/Treant
$PY -m scripts.det_cost run $E/final/tree $E/det/final -w 256 > $E/det/final.out 2>&1
$PY -m scripts.det_cost run $E/final/tree $E/det/final.head --header-only -w 256 > $E/det/final.head.out 2>&1
$PY -m scripts.det_cost compare $E/det/base $E/det/final --top 16 > $E/meas/final.compare.out 2>&1
$PY -I $E/memdisk.py $E/final/tree > $E/meas/final_disk.json
tail -1 $E/det/final.out
grep -E "modules=.* total=" $E/meas/final.compare.out
grep -E "sum=" $E/meas/final.compare.out | head -2
grep -E '"(own_total|modules)"' $E/meas/final_disk.json
echo VERIFY-DONE
