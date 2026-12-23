#!/usr/bin/env bash
# T1770: builds test.cu under two compilers and runs both, about a minute on one GPU.
#   bus run --gpus I --hours 0.2 --kind benchmark-timing --note ... -- './run.sh OUT'    (OUT: a new directory on scratch)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; OUT="${1:?usage: run.sh OUT}"
if [[ ! -e "$OUT" ]]; then
  mkdir -p "$OUT"
  for v in 13.3 12.9; do
    "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -arch=sm_103a -o "$OUT/test-$v" "$HERE/test.cu"
    "/usr/local/cuda-$v/bin/cuobjdump" -sass "$OUT/test-$v" > "$OUT/sass-$v.txt"
  done
fi
[[ "${2:-}" == build ]] && exit 0
nvidia-smi --query-gpu=name,driver_version,memory.used,utilization.gpu --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:?}"; date
for v in 13.3 12.9; do timeout 300 "$OUT/test-$v" | tee "$OUT/out-$v.txt"; done
date
