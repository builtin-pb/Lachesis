#!/usr/bin/env bash
set -euo pipefail

die() { echo "nan-extremum-half: $*" >&2; exit 1; }

here=$(cd -- "$(dirname -- "$0")" && pwd -P)
[[ $# == 0 || ( $# == 1 && $1 == --cpu-dry-run ) ]] || die "usage: run.sh [--cpu-dry-run]"
: "${OUT:?set OUT to a new output directory}"
mkdir -- "$OUT" || die "OUT must be unused and have an existing parent"
OUT=$(cd -- "$OUT" && pwd -P)
export LC_ALL=C

watchdog=$(command -v timeout || command -v gtimeout) || die "GNU timeout required"
build=("$watchdog" -k 5 "${BUILD_TIMEOUT:-180}")
measure=("$watchdog" -k 5 "${RUN_TIMEOUT:-120}")
python=("${PYTHON:-python3}" -B)
case ${FAMILY:-nan} in
    nan) report=("$here/report.py") audit=("$here/audit.py") ;;
    xorsign) report=("$here/xorsign.py") audit=("$here/xorsign.py" audit) ;;
    abs3) report=("$here/abs3.py") audit=("$here/abs3.py" audit) ;;
    *) die "FAMILY is nan, xorsign or abs3" ;;
esac
host=("${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror "$here/harness.cpp")

"${build[@]}" "${python[@]}" "${report[@]}" prepare "$OUT"

if [[ $# == 1 ]]; then
    "${build[@]}" "${host[@]}" -DNAN_CPU_ONLY -o "$OUT/harness"
    "${measure[@]}" "$OUT/harness" "$OUT/inputs.bin"
    "${measure[@]}" "${python[@]}" "${report[@]}" dry-check "$OUT" | tee "$OUT/cpu.results"
    exit
fi

: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to your allocated B300}"
export CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_MODULE_LOADING=EAGER CUDA_CACHE_DISABLE=1
cuda=${CUDA_ROOT:-/usr/local/cuda-13.3}
"${build[@]}" "$cuda/bin/ptxas" --version | tee "$OUT/ptxas.version"
"${build[@]}" "${host[@]}" -I"$cuda/include" -L"$cuda/lib64/stubs" -lcuda -o "$OUT/harness" \
    > "$OUT/host.build" 2>&1 || { cat "$OUT/host.build" >&2; die "CUDA driver harness build failed"; }
"${build[@]}" "$cuda/bin/ptxas" -O3 -arch=sm_103a "$OUT/kernel.ptx" -o "$OUT/kernel.cubin" \
    > "$OUT/ptxas.build" 2>&1 || { cat "$OUT/ptxas.build" >&2; die "ptxas failed"; }
"${build[@]}" "$cuda/bin/cuobjdump" -sass "$OUT/kernel.cubin" > "$OUT/kernel.sass"

status=0
"${build[@]}" "${python[@]}" "${audit[@]}" "$OUT/kernel.sass" | tee "$OUT/audit.results" || status=1
"${measure[@]}" "$OUT/harness" "$OUT/inputs.bin" "$OUT/kernel.cubin" "$OUT/actual.bin" | tee "$OUT/launch.log"
"${measure[@]}" "${python[@]}" "${report[@]}" classify "$OUT/inputs.bin" "$OUT/actual.bin" | tee "$OUT/report.results" || status=1
exit "$status"
