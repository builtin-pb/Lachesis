#!/bin/bash
# ours fa4-own: the ptxas run.py's hook runs (FlashAttention-4's own hook, flash_attn/cute/cute_dsl_ptxas.py, fixed),
# called as: ptxas-wrap.sh -arch=sm_XXX -O3 -o OUT.cubin IN.ptx. It applies the edit named in FA4_EDIT (edit.py),
# rewrites .version for the real assembler, assembles with FA4_PTXAS, archives the PTX, cubin and SASS under
# FA4_ARCHIVE as <FA4_KIND>-<FA4_EDIT>.{ptx,cubin,sass} and appends "<kind> <edit> <sha256 of cubin> ptxas <version> spin
# <FA4_SPIN>" to FA4_ARCHIVE/marker. FA4_SPIN (default 0) is edit.py's --spin.
# Any failure exits nonzero, and run.py's hook then stops the row (it never falls back to the embedded ptxas).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${FA4_EDIT:?}" "${FA4_PTXAS:?}" "${FA4_ARCHIVE:?}" "${FA4_KIND:?}"
args=("$@")
n=${#args[@]}
src=${args[$((n - 1))]}
out=""; arch=""
for ((i = 0; i < n - 1; i++)); do
  case ${args[$i]} in
    -o) out=${args[$((i + 1))]} ;;
    -arch=*) arch=${args[$i]} ;;
  esac
done
[ -n "$out" ] && [ -n "$arch" ] || { echo "ptxas-wrap: no -o or -arch in: $*" >&2; exit 2; }
ver=$("$FA4_PTXAS" --version | sed -n 's/.*release \([0-9]*\.[0-9]*\).*/\1/p')
case $ver in
  13.3) pv=9.3 ;;
  12.9) pv=8.8 ;;
  *) echo "ptxas-wrap: no PTX version rule for ptxas $ver" >&2; exit 2 ;;
esac
base=$FA4_ARCHIVE/$FA4_KIND-$FA4_EDIT
mkdir -p "$FA4_ARCHIVE"
cp "$src" "$base.orig.ptx"
spin=${FA4_SPIN:-0}
if [ "$FA4_EDIT" = none ]; then sp=""; else sp="--spin=$spin"; fi
python3 -I "$here/edit.py" "$FA4_EDIT" "$src" "$base.ptx" --version=$pv $sp 2> "$base.edit.log"
"$FA4_PTXAS" "$arch" -O3 -o "$out" "$base.ptx"
cp "$out" "$base.cubin"
"${CUDA_HOME:-/usr/local/cuda-13.3}/bin/cuobjdump" -sass "$base.cubin" > "$base.sass"
echo "$FA4_KIND $FA4_EDIT $(sha256sum < "$base.cubin" | cut -c1-64) ptxas $ver spin $([ "$FA4_EDIT" = none ] && echo 0 || echo "$spin")" >> "$FA4_ARCHIVE/marker"
