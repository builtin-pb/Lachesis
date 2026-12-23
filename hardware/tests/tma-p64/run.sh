#!/usr/bin/env bash
# Build test.cu with ptxas 13.3 and 12.9 and run each: CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch>
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; OUT="${1:?usage: run.sh OUT}"; mkdir "$OUT"
for v in 13.3 12.9; do
  B="$OUT/build-$v"; mkdir "$B"
  "/usr/local/cuda-$v/bin/nvcc" -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test.cu" -lcuda > "$B/build.txt" 2>&1
  "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build.txt"
  /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass"
  ( cd "$B" && { timeout 120 ./test > out.txt 2>&1; echo "exit $?" >> out.txt; } ); sed "s/^/[$v] /" "$B/out.txt"
done
