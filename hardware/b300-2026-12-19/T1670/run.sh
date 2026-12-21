#!/bin/bash
# T1670: run each build (build.sh's) on the one visible GPU, both placements; outputs to OUT/run-<build>.txt.
# Usage: OUT=<dir> run.sh <build dir> <cta launches per row> <clu iters> <clu launches per row> [cta|clu]
set -u
B=${1:?build dir}; LA=${2:?}; IT=${3:?}; LC=${4:?}; ONLY=${5:-}
mkdir -p "${OUT:?set OUT}"
for v in ${BUILDS:-13.3 12.9}; do
  f="$OUT/run-$v.txt"
  { date; nvidia-smi --query-gpu=index,uuid,memory.used,utilization.gpu --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:-0}"; } > "$f"
  rc=0; timeout --kill-after=5s "${TIMEOUT:-900}" "$B/$v/test" "ptxas-$v" "$LA" "$IT" "$LC" $ONLY >> "$f" 2>&1 || rc=$?
  { echo "exit=$rc"; date; nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:-0}"; } >> "$f"
  cat "$f"
done
