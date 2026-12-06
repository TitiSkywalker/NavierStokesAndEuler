#!/bin/bash
# measure.sh NN [STEP] — post-build, guard, det cost (full + head), compares, disk scan for stage NN.
set -uo pipefail
NN=$1
E=/data/liguchan/Lean/Treant/local/ns-e2e3
D=$(ls -d $E/stages/$NN-* 2>/dev/null | head -1)
export TMPDIR=/data/liguchan/tmp XDG_CACHE_HOME=/data/liguchan/.cache PIP_CACHE_DIR=/data/liguchan/.cache/pip
export LEAN_NUM_THREADS=256
PY=/data/liguchan/miniconda/envs/normal/bin/python
M="NavierStokes.ComparatorSolution,Euler.Solution,ComparatorChallenges.NavierStokes,ComparatorChallenges.Euler"
K="NavierStokes.Comparator.navier_stokes_breakdown_R3,NavierStokes.Comparator.navier_stokes_breakdown_periodic,Euler.euler_breakdown_R3,Euler.exists_compact_smooth_euler_singularity"
S=/data/liguchan/Lean/Treant/scripts/e2e
# post-build
( cd $E/work && lake build NavierStokes Euler ComparatorChallenges > $D/postbuild.log 2>&1 )
echo "postbuild rc=$? sorry=$(grep -c 'declaration uses .sorry.' $D/postbuild.log)" >> $D/postbuild.log
# guard
$S/guard_check.sh $E/work $D/guard.txt "$M" "$K" > /dev/null 2>&1
diff $E/meas/base_guard.txt $D/guard.txt > $D/guard.diff 2>&1; echo "guard diff bytes=$(stat -c %s $D/guard.diff)"
# det cost
cd /data/liguchan/Lean/Treant
$PY -m scripts.det_cost run $E/work $E/det/s$NN -w 256 > $E/det/s$NN.out 2>&1
$PY -m scripts.det_cost run $E/work $E/det/s$NN.head --header-only -w 256 > $E/det/s$NN.head.out 2>&1
PREV=""
for k in $(seq $((10#$NN-1)) -1 1); do c=$E/det/s$(printf %02d $k).tsv; [ -s "$c" ] && { PREV=$E/det/s$(printf %02d $k); break; }; done
[ -z "$PREV" ] && PREV=$E/det/base
$PY -m scripts.det_cost compare $PREV $E/det/s$NN --top 8 > $D/compare.out 2>&1
$PY -m scripts.det_cost compare $E/det/base $E/det/s$NN --top 0 > $D/cumulative.out 2>&1
# disk
$PY -I $E/memdisk.py $E/work > $E/meas/s${NN}_disk.json 2>&1
tail -1 $E/det/s$NN.out
grep -E "modules=.* total=" $D/compare.out $D/cumulative.out
grep -E '"(own_total|modules)"' $E/meas/s${NN}_disk.json
tail -1 $D/postbuild.log
