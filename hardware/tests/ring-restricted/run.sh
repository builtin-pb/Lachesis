#!/usr/bin/env bash
# Runs a test built by build.sh on the GPU the board gave: NAME=ring|grant BIN=<dir> OUT=<dir> run.sh ARGS... One process
# per toolchain, each with its GPU's memory and utilization before and after; the JIT's code is dumped beside the others.
set -u
here=$(cd "$(dirname "$0")" && pwd)
NAME="${NAME:?}"; BIN="${BIN:?}"; OUT="${OUT:?}"; mkdir -p "$OUT"; C=/usr/local/cuda-13.3
gpu() { nvidia-smi -i "$CUDA_VISIBLE_DEVICES" --query-gpu=memory.used,utilization.gpu,driver_version --format=csv,noheader; }
g++ -O1 -I$C/include "$here/jit_cubin.cpp" -o "$BIN/jit_cubin" -L$C/lib64/stubs -lcuda
$C/bin/cuobjdump -ptx "$BIN/$NAME-jit" | sed -n '/^\.version/,$p' > "$BIN/$NAME-jit.ptx"
"$BIN/jit_cubin" "$BIN/$NAME-jit.ptx" "$BIN/$NAME-jit.cubin" && $C/bin/cuobjdump -sass "$BIN/$NAME-jit.cubin" > "$BIN/$NAME-jit.sass"
for v in ${VERSIONS:-13.3 12.9 13.0 13.1 13.2 jit}; do
  log="$OUT/$NAME-$v.txt"
  { echo "== $NAME $v start $(date +%T) gpu $(gpu) sha256 $(sha256sum "$BIN/$NAME-$v" | cut -c1-16)"
    CUDA_MODULE_LOADING=EAGER timeout --kill-after=5 "${LIMIT:-300}" "$BIN/$NAME-$v" "$@"; echo "rc=$?"
    echo "== end $(date +%T) gpu $(gpu)"; } > "$log" 2>&1
done
