#!/bin/bash
# fa4-error: build, run (GPU) and check (CPU) FA4's one-CTA kernel against its proved output bound.
# Read the record's README (hardware/b300-2026-12-14/T1552/README.md) first.
# usage: OUT=<dir> go.sh build
#        OUT=<dir> go.sh run <configs>     one run.cpp process per line, on the GPU the board gave (CUDA_VISIBLE_DEVICES)
#        OUT=<dir> go.sh check <configs>   check.cpp per line, CPU only, capped at 128 GB
#   <configs>: lines `family sq sk nh nb grids seed` (grids comma-separated), `#` comments; each line's outputs go to
#   $OUT/<family>-q<sq>-k<sk>-h<nh>-b<nb>-s<seed>/ (a file:<dir> family named by <dir>'s last component; REAL in a
#   family is replaced by $REAL, capture.py's out root).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
ptx=${PTX:-$here/../../../kernels/in-scope/fa4-1cta.ptx}
: "${OUT:?set OUT}"
mkdir -p "$OUT/build"
export LC_ALL=C

each() {  # each <configs> <fn>: call fn family sq sk nh nb grids seed dir for every line
    local fam sq sk nh nb grids seed
    while read -r fam sq sk nh nb grids seed; do
        [[ -z ${fam:-} || $fam == \#* ]] && continue
        fam=${fam/REAL/${REAL:-REAL}}
        "$2" "$fam" "$sq" "$sk" "$nh" "$nb" "$grids" "$seed" "$OUT/${fam##*/}-q$sq-k$sk-h$nh-b$nb-s$seed"
    done < "$1"
}

case ${1:-} in
build)
    b=$OUT/build
    "$cuda/bin/ptxas" --version > "$b/ptxas-version.txt"
    sha256sum "$ptx" > "$b/ptx.sha256"
    "$cuda/bin/ptxas" -O3 -arch=sm_103a -v "$ptx" -o "$b/fa4-1cta.cubin" > "$b/ptxas.log" 2>&1
    sha256sum "$b/fa4-1cta.cubin" > "$b/cubin.sha256"
    (cd "$here" && sha256sum common.hpp run.cpp check.cpp go.sh capture.py summarize.py ../common/driver.hpp) > "$b/sources.sha256"
    "$cuda/bin/cuobjdump" -sass "$b/fa4-1cta.cubin" > "$b/fa4-1cta.sass"
    flags=(-O3 -march=native -ffp-contract=off -std=c++17 -pthread)
    g++ "${flags[@]}" -I"$cuda/include" "$here/run.cpp" -o "$b/run" -L"$cuda/lib64/stubs" -lcuda
    g++ "${flags[@]}" "$here/check.cpp" -o "$b/check"
    cat "$b/ptxas-version.txt" "$b/ptx.sha256" "$b/cubin.sha256" "$b/ptxas.log"
    ;;
run)
    nvidia-smi --query-gpu=index,name,driver_version,clocks.sm,clocks.max.sm,power.draw --format=csv > "$OUT/gpu.txt" || true
    one() {
        mkdir -p "$8"
        echo "== run $1 sq=$2 sk=$3 nh=$4 nb=$5 g=$6 seed=$7"
        timeout --kill-after=5s 600s "$OUT/build/run" "$OUT/build/fa4-1cta.cubin" "$8" "$1" "$2" "$3" "$4" "$5" "$6" "$7" \
            > "$8/run.out" 2>&1 || echo "run_exit=$?" >> "$8/run.out"
        grep -E "run_status|run_exit|diff|guard|_ms=" "$8/run.out" | tr '\n' ' '; echo
    }
    each "$2" one
    ;;
check)
    one() {
        echo "== check $(basename "$8")"
        ( ulimit -v $((128 * 1024 * 1024)); timeout 3600s "$OUT/build/check" "$8" "${THREADS:-32}" > "$8/check.out" 2>&1 ) \
            || echo "check_exit=$?" >> "$8/check.out"
        grep -E "violations|undecided|unwritten|ratio_max|check_exit|run_status|_guard_|_diff_|inputs_kept" "$8/check.out" | tr '\n' ' '; echo
    }
    each "$2" one
    ;;
*)
    echo "usage: OUT=<dir> $0 build | run <configs> | check <configs>" >&2
    exit 2
    ;;
esac
