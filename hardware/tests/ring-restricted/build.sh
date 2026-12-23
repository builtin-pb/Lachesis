#!/usr/bin/env bash
# Builds SRC (a .cu file) by every offline ptxas here and as PTX for the driver's JIT, with the SASS of each offline
# build: SRC=<file> BIN=<dir> build.sh. The grant test uses it too.
set -eu
SRC="${SRC:?}"; BIN="${BIN:?}"; name=$(basename "$SRC" .cu); mkdir -p "$BIN"
one() {
  local v=$1 cc=/usr/local/cuda-$1/bin
  "$cc/nvcc" -std=c++17 -O3 -gencode arch=compute_103a,code=sm_103a "$SRC" -o "$BIN/$name-$v"
  "$cc/cuobjdump" -sass "$BIN/$name-$v" > "$BIN/$name-$v.sass"
}
for v in ${VERSIONS:-12.9 13.0 13.1 13.2 13.3}; do one "$v" & done
/usr/local/cuda-13.3/bin/nvcc -std=c++17 -O3 -gencode arch=compute_103a,code=compute_103a "$SRC" -o "$BIN/$name-jit" &
wait
(cd "$BIN" && ls "$name"-*)
