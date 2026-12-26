#!/usr/bin/env bash
# run.sh build OUT          value.cu (T1881) and orders.cu (T1882) under ptxas 13.3 and 12.9, their SASS and its check. No GPU.
# run.sh value|orders OUT   run them on the one GPU CUDA_VISIBLE_DEVICES names, a minute or less each: OUT/<program>-<ptxas>.txt
set -euo pipefail
MODE=$1; mkdir -p "$2"; OUT=$(cd "$2" && pwd); cd "$(dirname "$0")"
for t in 13.3 12.9; do
  if [ "$MODE" = build ]; then for p in value orders; do
    ( ulimit -v 134217728; "/usr/local/cuda-$t/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$OUT/$p-$t" $p.cu )
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$OUT/$p-$t" > "$OUT/$p-$t.sass"
    python3 sass.py $p "$OUT/$p-$t.sass" > "$OUT/$p-$t.excerpt"
  done; else
    : "${CUDA_VISIBLE_DEVICES:?the one GPU the board gives you}"
    [ "$MODE" = value ] && a=pairs || a=${LAUNCHES:-4}
    { date '+%F %T %Z'; timeout 120 "$OUT/$MODE-$t" $a; echo "exit $?"; } > "$OUT/$MODE-$t.txt" 2>&1
  fi
done
