#!/usr/bin/env bash
# On the board's booking with CUDA_VISIBLE_DEVICES set to two GPUs:
#   bash hardware/b300-2026-12-26/ours/run.sh
# One visible GPU skips peers. BUILD_ONLY=1 needs no GPU. ROUNDS=1 is a smoke test.
# Exit 1 means a CUDA or harness failure, 2 means a silent calibration.
set -euo pipefail
args=()
case ${1:-all} in
    all) programs=(edges objects peers) ;;
    maps) programs=(objects); args=(maps) ;;
    bulk) programs=(bulk) ;;
    *) echo "usage: $0 [all|maps|bulk]" >&2; exit 1 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
arch=${ARCH:-sm_103a}
rounds=${ROUNDS:-128}
build=${BUILD_ONLY:-0}
[[ $rounds =~ ^[1-9][0-9]{0,4}$ ]] || { echo "Set ROUNDS to 1..99999" >&2; exit 1; }
if [[ $build != 1 && ! ${CUDA_VISIBLE_DEVICES:-} =~ ^[^,]+(,[^,]+)?$ ]]; then
    echo "Set CUDA_VISIBLE_DEVICES to one or two booked GPUs" >&2
    exit 1
fi

out=$(mktemp -d "${TMPDIR:-/tmp}/multi-launch.XXXXXXXX")
echo "artifacts=$out arch=$arch rounds=$rounds"
exec > >(tee "$out/run.txt") 2>&1
date
(cd "$here" && sha256sum run.sh *.cu *.cuh readonly.ptx)
"$cuda/bin/ptxas" --version
for p in "${programs[@]}"; do
    timeout 180 nice -n 10 "$cuda/bin/nvcc" -std=c++17 -O3 -lineinfo -gencode "arch=compute_${arch#sm_},code=$arch" \
        "$here/$p.cu" -L"$cuda/lib64/stubs" -lcuda -o "$out/$p"
    timeout 180 "$cuda/bin/cuobjdump" -sass "$out/$p" > "$out/$p.sass"
    sha256sum "$out/$p"
done
if [[ ${1:-all} == all ]]; then
    export READONLY_IMAGE="$here/readonly.ptx"
    if [[ -n ${PTXAS94:-} ]]; then
        "$PTXAS94" --version
        export READONLY_IMAGE="$out/readonly.cubin"
        timeout 180 nice -n 10 "$PTXAS94" "-arch=$arch" "$here/readonly.ptx" -o "$READONLY_IMAGE"
        timeout 180 "$(dirname "$PTXAS94")/nvdisasm" "$READONLY_IMAGE" > "$out/readonly.sass"
        sha256sum "$READONLY_IMAGE"
    else
        echo "readonly.ptx will use driver JIT"
    fi
fi
if [[ $build == 1 ]]; then exit 0; fi
export CUDA_MODULE_LOADING=EAGER
status=0
for p in "${programs[@]}"; do
    if [[ $p == peers && $CUDA_VISIBLE_DEVICES != *,* ]]; then
        echo "SKIP peers needs two booked GPUs"
        continue
    fi
    code=0
    timeout 180 "$out/$p" "$rounds" "${args[@]}" || code=$?
    echo "$p exit=$code"
    if ((code == 2 && status == 0)); then status=2; fi
    if ((code != 0 && code != 2)); then status=$code; fi
done
date
exit "$status"
