#!/bin/bash
# commit_stage.sh <NN> <step> <parent branch>: apply stages/NN-step/changes.patch onto treant/NN-step in branches/, commit, check == work, push
set -euo pipefail
NN=$1; STEP=$2; PARENT=$3; BIN=${BINSHA:-047a613}
E=/data/liguchan/Lean/Treant/local/ns-e2e2; ST=$E/stages/$NN-$STEP
R=$ST/report.json; P=$ST/changes.patch
SUM=$(python3 -c "import json;r=json.load(open('$R'));print(r['summary'])")
OK=$(python3 -c "import json;r=json.load(open('$R'));print(r['ok'])")
cd $E/branches
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo dirty; exit 1; }
git checkout -q -B treant/$NN-$STEP $PARENT
if [ "$OK" = True ] && [ -s $P ]; then
  git apply --whitespace=nowarn --index $P
  git commit -q -m "$STEP: $SUM

treant $BIN"
else
  git commit -q --allow-empty -m "$STEP: $SUM — no changes (ok=$OK)

treant $BIN"
fi
if [ "${NOCHECK:-}" != 1 ]; then
  d=$(diff -rq --exclude=.lake --exclude=.git $E/branches $E/work | head -5)
  [ -z "$d" ] || { echo "branch != work: $d"; exit 1; }
fi
git push -q -u origin treant/$NN-$STEP
git log --oneline -1; git show --stat HEAD | tail -1
