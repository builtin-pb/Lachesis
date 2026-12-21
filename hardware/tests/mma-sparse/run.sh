#!/usr/bin/env bash
# Build test.cu with ptxas 13.3 and 12.9, keep each build's SASS, refuse to run a build whose probe kernels lack their
# MMA, then run each mode (each bounded by 120 s).
#   CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch> [mode ...]
# Modes: place-f16 place-tf32 place-e4m3 arith-f16 arith-bf16 arith-tf32 arith-e4m3, each also with -pair (cta_group::2, M 256)
# (default: all, places first; the arith modes read
# the maps the place modes write in the same build directory, else the formula). Each build directory gets test,
# build.txt, test.sass, sass-excerpt.txt, out.txt, place-*-raw.txt (every perturbed nibble that changed D) and
# map_k<kind>_s<selector>.txt (row, chunk, lane, column offset, nibble).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?usage: run.sh OUT [mode ...]}"; shift
MODES=("$@"); [[ ${#MODES[@]} -eq 0 ]] && MODES=(place-f16 place-tf32 place-e4m3 place-f16-pair place-tf32-pair place-e4m3-pair arith-f16 arith-bf16 arith-tf32 arith-e4m3 arith-f16-pair arith-bf16-pair arith-tf32-pair arith-e4m3-pair)
[[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
mkdir -p "$OUT"
for v in 13.3 12.9; do
  B="$OUT/build-$v"; mkdir -p "$B"
  ( ulimit -v 134217728
    "/usr/local/cuda-$v/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test.cu" > "$B/build.txt" 2>&1
    "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build.txt"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass"
    grep -E "Function|UTC[A-Z]*MMA" "$B/test.sass" | sed 's/  */ /g' > "$B/sass-excerpt.txt" )
  # The instruction word of tcgen05.mma.sp is the dense one (sparsity is idesc bit 2, a run-time register); what marks
  # the sparse form is its metadata operand, the tmem register paired below the idesc register. Each probe kernel
  # probe<KIND, G> (KIND 0 kind::f16, KIND 1 kind::tf32: UTCHMMA; KIND 2 kind::mxf8f6f4.block_scale: UTCQMMA, with the
  # scale operand; G 2: .2CTA) must hold exactly one MMA of that form.
  for kg in 0:1 1:1 2:1 0:2 1:2 2:2; do
    k=${kg%:*}; g=${kg#*:}
    I=UTCHMMA; [[ $k == 2 ]] && I=UTCQMMA; [[ $g == 2 ]] && I=$I.2CTA
    sel=$(awk -v f="_Z5probeILi${k}ELi${g}EE" -v I="$I " '/Function :/ {on = index($0, f) > 0} on && index($0, I)' "$B/test.sass")
    n=$(printf '%s\n' "$sel" | grep -E -c "$I"' gdesc\[UR[0-9]+\], gdesc\[UR[0-9]+\], tmem\[UR[0-9]+\], tmem\[UR[0-9]+\], idesc\[UR[0-9]+\](, tmem\[UR[0-9]+\])?' || true)
    pair=$(printf '%s\n' "$sel" | sed -E 's/.*tmem\[UR([0-9]+)\], idesc\[UR([0-9]+)\].*/\1 \2/' | awk '{print ($2 == $1 + 1) ? "paired" : "unpaired"}' | sort -u | tr '\n' ' ')
    if [[ "$n" != 1 || "$pair" != "paired " ]]; then echo "[$v] REFUSE probe<$k,$g> has $n $I ($pair metadata operand)"; exit 3; fi
    echo "[$v] SASS probe<$k,$g> $I with paired metadata operand: ok"
  done
  for m in "${MODES[@]}"; do
    ( cd "$B" && { rc=0; timeout 120 ./test "$m" >> out.txt 2>&1 || rc=$?; echo "exit $m $rc" >> out.txt; } )
  done
  grep -E "^(DEVICE|PREDICTOR|BASELINE|PLACEMENT|ORDER|SCALEMAP|MAPSRC|ARITH_TOTAL|VERDICT|TIMEOUT|CUDA_ERROR|exit)" "$B/out.txt" | sed "s/^/[$v] /"
done
