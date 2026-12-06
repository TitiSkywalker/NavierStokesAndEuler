#!/bin/bash
# commit_stage.sh NN STEP PARENT — branch treant/NN-step off PARENT, apply the step's patch, put the
# stage README in as README.md, commit, push. Refuses if the branch tree differs from work beyond README.md.
set -euo pipefail
NN=$1; STEP=$2; PARENT=$3
E=/data/liguchan/Lean/Treant/local/ns-e2e3; D=$E/stages/$NN-$STEP
R=$D/report.json; P=$D/changes.patch
cd $E/branches
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo dirty; exit 1; }
git checkout -q -B treant/$NN-$STEP $PARENT
if [ -s $P ]; then git apply --whitespace=nowarn --index $P; fi
[ -f $D/README.md ] && cp $D/README.md README.md && git add README.md
SUM=$(/data/liguchan/miniconda/envs/normal/bin/python -c "import json;r=json.load(open('$R'));print(r['summary'])")
OK=$(/data/liguchan/miniconda/envs/normal/bin/python -c "import json;r=json.load(open('$R'));print(r['ok'])")
git commit -q -m "$STEP: $SUM (ok=$OK)

stage $NN of the Treant performance run; treant 32e0328"
d=$(diff -rq --exclude=.lake --exclude=.git $E/branches $E/work | grep -v "README.md" | head -5 || true)
[ -z "$d" ] || { echo "branch != work: $d"; exit 1; }
git push -q -u origin treant/$NN-$STEP
git log --oneline -1; git show --stat HEAD | tail -2
