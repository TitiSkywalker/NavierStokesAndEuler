#!/bin/bash
# run_stage.sh NN STEP — one --step invocation, sampled; then name the step's pipeline dir by global
# number. The plan dir is always 01-<step>; a second dead_modules (stage 08) would delete the first
# run's 01-dead_modules, so that one is moved aside (.saved-...) for the duration and put back after.
set -uo pipefail
NN=$1; STEP=$2
E=/data/liguchan/Lean/Treant/local/ns-e2e3
export TMPDIR=/data/liguchan/tmp XDG_CACHE_HOME=/data/liguchan/.cache PIP_CACHE_DIR=/data/liguchan/.cache/pip
export LEAN_NUM_THREADS=${W:-256} RUST_LOG=info
D=$E/stages/$NN-$STEP; mkdir -p $D
P=$E/work/.lake/treant/pipeline
SAVED=""
if [ "$STEP" = dead_modules ] && [ "$NN" != 01 ] && [ -d $P/01-dead_modules ]; then
  SAVED=$P/.saved-01-dead_modules; mv $P/01-dead_modules $SAVED
fi
cd $E
/usr/bin/time -v ${BIN:-$E/treant-32e0328} optimize --config optimize.toml --step $STEP --copy-build -w ${W:-256} --report $D/report-full.json > $D/pipeline.log 2>&1 &
TP=$!
/data/liguchan/miniconda/envs/normal/bin/python $E/sampler.py $TP $D/util.tsv $D/pipeline.log > /dev/null 2>>$D/sampler.err &
SP=$!
wait $TP; echo "rc=$?" > $D/run.rc
kill $SP 2>/dev/null
[ -n "$SAVED" ] && mv $SAVED $P/01-dead_modules
plan=$(ls -d $P/01-${STEP}* 2>/dev/null | head -1)
if [ -n "$plan" ]; then
  label=${plan#*/01-}
  cp -r "$plan/." "$D/"; cp $P/summary.md "$D/" 2>/dev/null
  if [ "$NN" != "01" ]; then mv "$plan" "$P/$NN-$label" && echo "moved $plan -> $P/$NN-$label"; fi
  echo "plan=$plan"
else
  echo "NO PLAN DIR for $STEP"; exit 2
fi
tail -3 $D/pipeline.log
