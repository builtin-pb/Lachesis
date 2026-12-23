#!/usr/bin/env bash
# Every tcgen05.cp shape at each Tensor Memory column 0-8 and 12, one CTA and paired, one process a case (a fault ends its context).
#   CUDA_VISIBLE_DEVICES=<an empty GPU taken through the agent-bus board> ./run.sh <new output directory on scratch>
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; OUT="${1:?usage: run.sh OUT}"
[[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
mkdir -p "$OUT"
for v in 13.3 12.9; do
  "/usr/local/cuda-$v/bin/nvcc" -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$OUT/test-$v" "$HERE/test.cu"
  for g in 1 2; do for s in 0 1 2 3 4 5; do for c in 0 1 2 3 4 5 6 7 8 12; do
    timeout 20 "$OUT/test-$v" $s $g $c 2>&1 || echo "exit $?"
  done; done; done > "$OUT/out-$v.txt"
done
