#!/bin/bash
# Usage: stage.sh <NN> <step>  -- run one performance-line step on work/, copy its record to stages/NN-step,
# post-build check, det_cost (full + header). Commit/push is separate (commit_stage.sh).
set -uo pipefail
export TMPDIR=/data/liguchan/tmp XDG_CACHE_HOME=/data/liguchan/.cache PIP_CACHE_DIR=/data/liguchan/.cache/pip
W=${W:-128}; export LEAN_NUM_THREADS=$W RUST_LOG=info
E=/data/liguchan/Lean/Treant/local/ns-e2e2; cd $E
NN=$1; STEP=$2; BIN=${BIN:-./treant-047a613}; ST=stages/$NN-$STEP; mkdir -p $ST det
PY=/data/liguchan/miniconda/envs/normal/bin/python
/usr/bin/time -v $BIN optimize --config ${CONFIG:-optimize.toml} --copy-build -w $W --step $STEP --report $ST/report-full.json > $ST/pipeline.log 2>&1 &
TP=$!; echo $TP > $ST/pid
$PY sampler.py $TP $ST/util.tsv $ST/pipeline.log 2>> $ST/sampler.err &
wait $TP; RC=$?; echo "treant rc=$RC" >> $ST/pipeline.log
if [ $RC -ne 0 ] && [ $RC -ne 1 ]; then echo "treant killed or crashed (rc=$RC)" >> $ST/pipeline.log; echo STAGE-DONE >> $ST/pipeline.log; exit 1; fi
D=$(ls -d work/.lake/treant/pipeline/01-${STEP}* | head -1)
cp -r $D/. $ST/; cp work/.lake/treant/pipeline/summary.md $ST/ 2>/dev/null
BASE=$(basename $D); NEW=$NN-${BASE#01-}; [ "$BASE" = "$NEW" ] || mv $D work/.lake/treant/pipeline/$NEW
if [ ! -s $ST/changes.patch ]; then echo "empty patch: det_cost skipped" >> $ST/pipeline.log; echo STAGE-DONE >> $ST/pipeline.log; exit 0; fi
(cd work && lake build NavierStokes Euler ComparatorChallenges > $E/$ST/postbuild.log 2>&1; echo "postbuild rc=$? sorry=$(grep -c 'declaration uses .sorry.' $E/$ST/postbuild.log)" >> $E/$ST/postbuild.log)
M="NavierStokes.ComparatorSolution,Euler.Solution,ComparatorChallenges.NavierStokes,ComparatorChallenges.Euler"
K="NavierStokes.Comparator.navier_stokes_breakdown_R3,NavierStokes.Comparator.navier_stokes_breakdown_periodic,Euler.euler_breakdown_R3,Euler.exists_compact_smooth_euler_singularity"
/data/liguchan/Lean/Treant/scripts/e2e/guard_check.sh $E/work $ST/guard.txt "$M" "$K" > /dev/null 2>&1
diff $E/base_guard.txt $ST/guard.txt > $ST/guard.diff 2>&1; echo "guard diff rc=$?" >> $E/$ST/postbuild.log
cd /data/liguchan/Lean/Treant
$PY -m scripts.det_cost run $E/work $E/det/s$NN -w $W > $E/det/s$NN.out 2>&1
$PY -m scripts.det_cost run $E/work $E/det/s$NN.head -w $W --header-only > $E/det/s$NN.head.out 2>&1
echo STAGE-DONE >> $E/$ST/pipeline.log
