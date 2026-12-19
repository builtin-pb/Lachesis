#!/usr/bin/env bash
# Build test.cu, test-b.cu and test-c.cu with ptxas 13.3 and 12.9 (sm_103a), keep each build's SASS and audit, and run
# on the GPU the caller took through the agent-bus board:
#   ./run.sh build OUT                         build into a new directory OUT (on scratch, not the repo)
#   CUDA_VISIBLE_DEVICES=<GPU> ./run.sh safe OUT    T1583 (test-c), T1582 (test-b, four levers), T1581's `whole` row
#   CUDA_VISIBLE_DEVICES=<GPU> ./run.sh row OUT R   one T1581 row (zeros, other, ff, random) in its own process, 13.3
#                                                   build only; may fault: only on a GPU no one else is using
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
CMD="${1:?usage: run.sh build|safe|row OUT [ROW]}"; OUT="${2:?usage: run.sh build|safe|row OUT [ROW]}"
case "$CMD" in
build)
  [[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
  for v in 13.3 12.9; do
    B="$OUT/$v"; mkdir -p "$B"
    for t in "" -b -c; do
      ( ulimit -v 134217728
        "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test$t" "$HERE/test$t.cu" -lcuda > "$B/build$t.txt" 2>&1
        "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build$t.txt"
        /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test$t" > "$B/test$t.sass"
        python3 "$HERE/audit.py" "$B/test$t.sass" > "$B/audit$t.txt" )
    done
  done ;;
safe)
  for v in 13.3 12.9; do
    B="$OUT/$v"
    ( cd "$B" && { date; timeout 300 ./test-c; echo "rc=$?"; } > out-c.txt 2>&1 ); grep -E "^(RESULT|DONE|CUDA_ERROR|rc=)" "$B/out-c.txt" | sed "s/^/[c $v] /"
    ( cd "$B" && { date; for m in "4000 4 0 0" "4000 4 0 1023" "4000 4 3 0" "4000 4 3 1023"; do timeout 600 ./test-b $m; echo "rc=$?"; done; } > out-b.txt 2>&1 )
    grep -E "^(TOTAL|CUDA_ERROR|rc=)" "$B/out-b.txt" | sed "s/^/[b $v] /"
    ( cd "$B" && { date; timeout 300 ./test whole; echo "rc=$?"; } > out-whole.txt 2>&1 ); grep -E "^(RESULT|CUDA_ERROR|rc=)" "$B/out-whole.txt" | sed "s/^/[a $v] /"
  done ;;
row)
  R="${3:?row}"; B="$OUT/13.3"
  G="${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES}"
  smi() { nvidia-smi -i "$G" --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader
          echo "processes: $(nvidia-smi -i "$G" --query-compute-apps=pid --format=csv,noheader | wc -l)"; }
  ( cd "$B" && { date; smi; timeout 300 ./test "$R"; echo "rc=$?"; smi; } > "out-$R.txt" 2>&1 )
  grep -E "^(RESULT|CUDA_ERROR|rc=|launch=)" "$B/out-$R.txt" | sed "s/^/[a 13.3 $R] /" ;;
*) echo "usage: run.sh build|safe|row OUT [ROW]" >&2; exit 2 ;;
esac
