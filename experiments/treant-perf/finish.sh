#!/bin/bash
# finish.sh <NN> <step> <parent branch>: compare det_cost, commit the stage branch, push, print a summary
set -uo pipefail
E=/data/liguchan/Lean/Treant/local/ns-e2e2; NN=$1; STEP=$2; PARENT=$3
PY=/data/liguchan/miniconda/envs/normal/bin/python; ST=$E/stages/$NN-$STEP
cd /data/liguchan/Lean/Treant
$PY -m scripts.det_cost compare $E/det/base $E/det/s$NN --top 8 > $ST/compare.out 2>&1
grep -E "modules, total" $E/det/s$NN.out >> $ST/compare.out
cat $ST/compare.out
$PY -c "import json;r=json.load(open('$ST/report.json'));print('ok=',r['ok'],'|',r['summary'],'| secs=',round(r['seconds']),'| builds=',r['builds'],'| lines -/+ =',r['lines_removed'],'/',r['lines_added'])"
[ -f $ST/guard.diff ] && echo "guard diff bytes=$(stat -c %s $ST/guard.diff)"
tail -1 $ST/postbuild.log
$E/commit_stage.sh $NN $STEP $PARENT
