#!/usr/bin/env bash
# Build test-a.cu to test-d.cu with ptxas 13.3 and 12.9 (sm_103a), keep each build's SASS and audit, and
# run every binary on the GPU the caller took through the agent-bus board:
#   CUDA_VISIBLE_DEVICES=<GPU> ./run.sh <new output directory on scratch>
# test-a and test-b run with their defaults (T1578); test-c and test-d run at four levers (T1579, T1580: delay mask,
# T's own backlog).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?usage: run.sh OUT}"
[[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
mkdir -p "$OUT"
for t in a b c d; do
  for v in 13.3 12.9; do
    B="$OUT/$t-$v"; mkdir -p "$B"
    ( ulimit -v 134217728
      "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test-$t.cu" > "$B/build.txt" 2>&1
      "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build.txt"
      /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test-$t.sass"
      python3 "$HERE/audit.py" "$B/test-$t.sass" > "$B/audit.txt" )
    if [[ $t == c || $t == d ]]; then
      ( cd "$B" && for m in "511 8" "2047 8" "2047 64" "8191 256"; do timeout 600 ./test 100000 4 $m; echo "rc=$?"; done > out.txt 2>&1 )
    else
      ( cd "$B" && { timeout 600 ./test; echo "rc=$?"; } > out.txt 2>&1 )
    fi
    grep -E "^(TOTAL|CUDA_ERROR|rc=)" "$B/out.txt" | sed "s/^/[$t $v] /"
  done
done
