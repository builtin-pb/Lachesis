#!/usr/bin/env bash
# Build test.cu with ptxas 13.3 and 12.9 (sm_103a), keep each build's SASS and audit, and run each binary at four
# levers on the GPU the caller took through the agent-bus board; then build, but do not run, the audit's positive
# control (shared-operand.cu: the wait loop's poll counter as a plain "+r" operand, which ptxas lets share the parity
# register, so a second poll asks for the previous phase), whose audit must print CHECK:
#   CUDA_VISIBLE_DEVICES=<GPU> ./run.sh <new output directory on scratch>
# Levers (argv: phases per cluster per launch, launches, flood, delay exponents of the arrivers, the observer before its
# wait, and the calibration's delay): no flood; barrier flood; barrier and DSMEM-store flood; barrier flood, short delays.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?usage: run.sh OUT}"
[[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
mkdir -p "$OUT"
for v in 13.3 12.9; do
  B="$OUT/$v"; mkdir -p "$B"
  ( ulimit -v 134217728
    "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test.cu" > "$B/build.txt" 2>&1
    "/usr/local/cuda-$v/bin/ptxas" --version | tail -2 >> "$B/build.txt"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass"
    python3 "$HERE/audit.py" "$B/test.sass" > "$B/audit.txt" || echo "AUDIT CHECK $v" )
  ( cd "$B" && {
      date; nvidia-smi -i "${CUDA_VISIBLE_DEVICES:-0}" --query-gpu=index,name,memory.used,utilization.gpu,driver_version --format=csv,noheader
      for m in "240000 8 0 12 12 13" "120000 8 1 12 12 13" "120000 8 2 12 12 13" "120000 8 1 6 6 10"; do
        rc=0; timeout 300 ./test $m 60 || rc=$?; echo "rc=$rc"
      done; date; } > out.txt 2>&1 )
  grep -E "^(TOTAL|CUDA_ERROR|TIMEOUT|rc=)" "$B/out.txt" | sed "s/^/[$v] /" | cut -c1-200
done
sed 's/"+&r"(polls)/"+r"(polls)/' "$HERE/test.cu" > "$OUT/shared-operand.cu"
for v in 13.3 12.9; do
  B="$OUT/control-$v"; mkdir -p "$B"
  ( ulimit -v 134217728
    "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$OUT/shared-operand.cu" > "$B/build.txt" 2>&1
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass"
    python3 "$HERE/audit.py" "$B/test.sass" > "$B/audit.txt" && echo "CONTROL NOT FLAGGED $v" || echo "[control $v] audit CHECK as expected" )
done
