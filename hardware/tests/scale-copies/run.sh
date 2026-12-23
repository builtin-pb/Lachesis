#!/usr/bin/env bash
# Build test.cu with ptxas 13.3 and 12.9, keep each build's SASS, check it (sass.py) and run it.
#   CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <new output directory on scratch> [iterations [spin step]]
# DEFS=-DMORE builds the second set of rows (T1730's second run). BUILD_ONLY=1 stops before the GPU. Each build directory gets test, build.txt, test.sass, sass.txt and out.txt.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?usage: run.sh OUT [iterations [spin step]]}"; shift
if [[ -z "${RUN_ONLY:-}" ]]; then
  [[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
  for v in 13.3 12.9; do
    B="$OUT/build-$v"; mkdir -p "$B"
    ( ulimit -v 134217728
      "/usr/local/cuda-$v/bin/nvcc" ${DEFS:-} -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test.cu" > "$B/build.txt" 2>&1
      "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build.txt"
      /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass" )
    python3 "$HERE/sass.py" "$B/test.sass" > "$B/sass.txt"
  done
fi
[[ -n "${BUILD_ONLY:-}" ]] && exit 0
for v in 13.3 12.9; do
  B="$OUT/build-$v"
  ( cd "$B" && { timeout 1200 ./test "$@" > out.txt 2>&1; echo "exit $?" >> out.txt; } )
  python3 "$HERE/summary.py" "$B/out.txt" | sed "s/^/[$v] /"
done
