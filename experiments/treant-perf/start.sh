#!/bin/bash
# start.sh <tag> [binary] [extra args]: pipeline in background + sampler; logs pipeline-<tag>.log
cd /data/liguchan/Lean/Treant/local/ns-e2e2
T=$1; shift
nohup ./run_pipeline.sh "$@" >> pipeline-$T.log 2>&1 &
echo $! > pipeline-$T.pid
nohup /data/liguchan/miniconda/envs/normal/bin/python sampler.py $(cat pipeline-$T.pid) util-$T.tsv pipeline-$T.log > /dev/null 2>> sampler-$T.err &
cat pipeline-$T.pid
