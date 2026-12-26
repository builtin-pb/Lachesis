#!/usr/bin/env bash
# ours: every form of gen.py on the GPU, per toolchain (README.md).
#   GEN=/abs/gen-dir OUT=/abs/new-dir PTXAS_LIST="/usr/local/cuda-13.3/bin/ptxas ... jit" run.sh
# GEN holds `gen.py forms`'s output. Per toolchain, OUT/<tag>/ gets toolchain.txt, cubin/<id>.cubin (or <id>.jit.cubin
# under res/ for the JIT), sass/<id>.sass, ptxas_failed.txt and, unless ASSEMBLE_ONLY=1, res/<id>.out (the rows'
# destinations) and harness.txt; <tag> is ptxas's version (13.3.73, 12.9.86) or jit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
common="$here/../common"
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
arch=${CUDA_ARCH:-sm_103a}
: "${GEN:?Set GEN to gen.py forms output}" "${OUT:?Set OUT to a new absolute directory}" "${PTXAS_LIST:?Set PTXAS_LIST}"
[[ $OUT == /* && ! -e $OUT ]] || { echo "OUT must be a new absolute path" >&2; exit 2; }
mkdir -p "$OUT"
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    "${CXX:-g++}" -O2 -std=c++17 -pthread -I"$cuda/include" -I"$common" "$here/harness.cpp" \
        -o "$OUT/harness" -L"$cuda/lib64/stubs" -lcuda
fi
ids=$(cut -f1 "$GEN/manifest.tsv")
for tool in $PTXAS_LIST; do
    if [[ $tool == jit ]]; then
        [[ ${ASSEMBLE_ONLY:-0} == 1 ]] && { echo "skip jit (ASSEMBLE_ONLY)"; continue; }
        tag=jit
    else
        tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    fi
    d=$OUT/${tag:?cannot read the version of $tool}
    mkdir -p "$d/cubin" "$d/sass" "$d/res"
    : > "$d/ptxas_failed.txt"
    if [[ $tag == jit ]]; then
        echo "driver JIT ($(nvidia-smi --query-gpu=driver_version --format=csv,noheader | head -1))" > "$d/toolchain.txt"
    else
        { "$tool" --version; "$cuda/bin/cuobjdump" --version; } > "$d/toolchain.txt"
        export tool d arch
        printf '%s\n' $ids | xargs -P 16 -I{} sh -c \
            '"$tool" -O3 -arch="$arch" "$GEN/ptx/{}.ptx" -o "$d/cubin/{}.cubin" 2> "$d/cubin/{}.err" || echo {} >> "$d/ptxas_failed.txt"'
        echo "== $tag: $(ls "$d/cubin" | grep -c cubin) cubins, $(wc -l < "$d/ptxas_failed.txt") ptxas failures"
    fi
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        if [[ $tag == jit ]]; then
            timeout --kill-after=5s 900s "$OUT/harness" "$GEN/ptx" ptx "$GEN/in" "$d/res" "$GEN/manifest.tsv" > "$d/harness.txt" 2>&1 || { echo "harness exit $?" >> "$d/harness.txt"; }
            for c in "$d"/res/*.jit.cubin; do b=$(basename "$c" .jit.cubin); mv "$c" "$d/cubin/$b.cubin"; done
        else
            timeout --kill-after=5s 900s "$OUT/harness" "$d/cubin" cubin "$GEN/in" "$d/res" "$GEN/manifest.tsv" > "$d/harness.txt" 2>&1 || { echo "harness exit $?" >> "$d/harness.txt"; }
        fi
        tail -n 2 "$d/harness.txt"
    fi
    export cuda d
    ls "$d/cubin" | grep '\.cubin$' | sed 's/\.cubin$//' | xargs -P 16 -I{} sh -c '"$cuda/bin/cuobjdump" -sass "$d/cubin/{}.cubin" > "$d/sass/{}.sass"'
done
