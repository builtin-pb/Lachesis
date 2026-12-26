#!/usr/bin/env bash
# cta2-whole: the whole captured fa4-clc-causal-2cta timed with the two-CTA pick's ring edits. Read README.md first.
# From the checkout root, on a CUDA Linux host:
#   ASSEMBLE_ONLY=1 OUT=/abs/new/dir hardware/tests/cta2-whole/go.sh   # preflight, no GPU
#   CUDA_VISIBLE_DEVICES=<one free B300> OUT=/abs/new/dir hardware/tests/cta2-whole/go.sh
# Per ptxas release in RELEASES (default 13.3 12.9; each found as CUDA_PREFIX<release>/bin/ptxas, default
# /usr/local/cuda-<release>, or on PATH by its version), into OUT/<ptxas version>/: each arm's PTX written by edit.py
# from kernels/in-scope/fa4-clc-causal-2cta.ptx (with its .sites), assembled for CUDA_ARCH (default sm_103a) with -v,
# disassembled (that release's cuobjdump) and audited against B (audit.py; .audit). Any edit, ptxas or cuobjdump
# failure, or an audit FAIL of B or CAL, stops the run before GPU work; another arm whose audit FAILs under a toolchain
# is left out of that toolchain's benches (and the exit is 1), so it cannot cost the others their measurements. Then,
# unless ASSEMBLE_ONLY=1, per toolchain and shape in SHAPES (default
# production witness f4k f8k), the harness (ROUNDS rounds, default 400; a bench still running after KILL seconds,
# default 300, is killed) with an nvidia-smi sampler, into OUT/<version>/<shape>/{bench.out,checks.txt,timing.csv,
# gpu.csv,summary.md}. ARMS (default B E A G1 G7 F G8 G9 CAL; W and G4, timed in T1450, still build when named)
# picks arms, B first and CAL kept. TMAPS (default driver; or
# captured) picks the tensor maps the harness launches with (harness.cpp, README). Exit 1 if anything failed;
# every bench must show bench_exit=0.
# CUDA numbers devices as nvidia-smi does here, so CUDA_VISIBLE_DEVICES and the sampler name the same B300.
set -euo pipefail
export LC_ALL=C CUDA_CACHE_DISABLE=1 CUDA_DISABLE_PTX_JIT=1 CUDA_DEVICE_ORDER=PCI_BUS_ID

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo=$(cd -- "$here/../../.." && pwd -P)
kernel=$repo/kernels/in-scope/fa4-clc-causal-2cta.ptx
releases=${RELEASES:-13.3 12.9}
shapes=${SHAPES:-production witness f4k f8k}
rounds=${ROUNDS:-400}
kill=${KILL:-300}
arch=${CUDA_ARCH:-sm_103a}
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
prefix=${CUDA_PREFIX:-/usr/local/cuda-}
read -r -a arms <<< "${ARMS:-B E A G1 G7 F G8 G9 CAL}"
threads() { case $1 in W | G4) echo 544 ;; *) echo 512 ;; esac; }

die() {
    printf 'cta2-whole: %s\n' "$*" >&2
    exit 1
}
[[ ${arms[0]:-} == B && " ${arms[*]} " == *" CAL "* ]] || die 'ARMS must start with B and include CAL'
[[ ${ASSEMBLE_ONLY:-0} == 1 || -n ${CUDA_VISIBLE_DEVICES:-} ]] || die 'set CUDA_VISIBLE_DEVICES to one free B300 (ASSEMBLE_ONLY=1 needs none)'
[[ -n ${OUT:-} ]] || die 'set OUT to a new or empty directory'
mkdir -p -- "$OUT"
[[ -z $(ls -A -- "$OUT") ]] || die 'OUT must name a new or empty directory'
out=$(cd -- "$OUT" && pwd -P)
echo "Results: $out"
git -C "$repo" rev-parse HEAD > "$out/head.txt" 2>/dev/null || true
sha256sum "$kernel" > "$out/kernel.sha256"

find_ptxas() {  # the ptxas of a release: CUDA_PREFIX<release>/bin first, then PATH
    local bin version
    for bin in "$prefix$1/bin" ${PATH//:/ }; do
        [[ -x $bin/ptxas ]] || continue
        version=$("$bin/ptxas" --version 2>&1) || continue
        if [[ $version =~ release[[:space:]]+([0-9]+\.[0-9]+),[[:space:]]+V([0-9.]+) && ${BASH_REMATCH[1]} == "$1" ]]; then
            printf '%s %s\n' "$(cd -- "$bin" && pwd -P)" "${BASH_REMATCH[2]}"
            return
        fi
    done
}

status=0
dirs=()
for release in $releases; do
    bin= version=
    read -r bin version <<< "$(find_ptxas "$release")" || true
    [[ -n ${bin:-} ]] || die "no ptxas of release $release"
    [[ -x $bin/cuobjdump ]] || die "no cuobjdump beside $bin/ptxas"
    dir=$out/$version
    mkdir -p -- "$dir"
    dirs+=("$dir")
    "$bin/ptxas" --version > "$dir/ptxas.version"
    printf '\n== ptxas %s (%s) ==\n' "$version" "$bin"
    for arm in "${arms[@]}"; do
        python3 -I -B "$here/edit.py" "$arm" "$kernel" "$dir/$arm.ptx" "$dir/$arm.sites" > /dev/null || die "edit.py $arm"
        rc=0
        "$bin/ptxas" -O3 -v -arch="$arch" "$dir/$arm.ptx" -o "$dir/$arm.cubin" > "$dir/$arm.ptxas.log" 2>&1 || rc=$?
        if (( rc )); then
            tail -n 20 "$dir/$arm.ptxas.log"
            die "ptxas $version exit $rc on $arm (log: $dir/$arm.ptxas.log)"
        fi
        "$bin/cuobjdump" -sass "$dir/$arm.cubin" > "$dir/$arm.sass" || die "cuobjdump $version on $arm"
    done
    : > "$dir/timed.txt"  # the arms whose audit passed, timed under this toolchain
    for arm in "${arms[@]}"; do
        rc=0
        python3 -I -B "$here/audit.py" "$arm" "$dir/$arm.sass" "$dir/B.sass" "$dir/$arm.ptxas.log" "$dir/B.ptxas.log" \
            > "$dir/$arm.audit" || rc=$?
        printf '%s %s: %s; %s\n' "$version" "$arm" "$(head -n 1 "$dir/$arm.audit")" \
            "$(grep -m1 -o 'Used [0-9]* registers' "$dir/$arm.ptxas.log" || echo 'registers ?')"
        if (( rc )); then
            grep '^FAIL' "$dir/$arm.audit" || true
            status=1
            [[ $arm != B && $arm != CAL ]] || die "$version $arm's audit failed: no GPU work (read $dir/$arm.audit)"
            echo "$version $arm: left out of this toolchain's benches"
        else
            echo "$arm" >> "$dir/timed.txt"
        fi
    done
done

if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    work=$out/harness
    mkdir -p -- "$work"
    "${CXX:-g++}" -O2 -std=c++17 -Wall -Wextra -pthread -I"$cuda/include" "$here/harness.cpp" -o "$work/harness" \
        -L"$cuda/lib64/stubs" -lcuda > "$work/build.log" 2>&1 || { cat "$work/build.log"; die 'harness build failed'; }
    smi=$(command -v nvidia-smi || true)
    for dir in "${dirs[@]}"; do
        for shape in $shapes; do
            run=$dir/$shape
            mkdir -p -- "$run"
            armv=()
            for arm in $(< "$dir/timed.txt"); do
                t=$(threads "$arm")
                armv+=("$arm=$dir/$arm.cubin$([[ $t == 512 ]] || echo "@$t")")
            done
            printf '\n== %s %s ==\n' "${dir##*/}" "$shape"
            sampler=
            if [[ -n $smi ]]; then
                "$smi" ${CUDA_VISIBLE_DEVICES:+-i "${CUDA_VISIBLE_DEVICES%%,*}"} --query-compute-apps=pid,name \
                    --format=csv,noheader > "$run/apps.txt" 2>&1 || true
                "$smi" ${CUDA_VISIBLE_DEVICES:+-i "${CUDA_VISIBLE_DEVICES%%,*}"} \
                    --query-gpu=timestamp,clocks.sm,power.draw,temperature.gpu,clocks_event_reasons.active \
                    --format=csv,noheader -lms 500 > "$run/gpu.csv" 2>&1 &
                sampler=$!
            fi
            rc=0
            timeout --kill-after=5s "${kill}s" "$work/harness" "$shape" "$rounds" "$run/timing.csv" "$run/checks.txt" \
                "${armv[@]}" > "$run/bench.out" 2>&1 || rc=$?
            if [[ -n $sampler ]]; then kill "$sampler" 2> /dev/null || true; wait "$sampler" 2> /dev/null || true; fi
            printf 'bench_exit=%s\n' "$rc" >> "$run/bench.out"
            cat "$run/bench.out" "$run/checks.txt" 2> /dev/null || true
            if (( rc != 0 )); then status=1; fi
            if [[ -s $run/timing.csv ]]; then
                python3 -I -B "$here/price.py" "$run/timing.csv" "$run/checks.txt" "$run/bench.out" "$run/gpu.csv" \
                    > "$run/summary.md" || status=1
                cat "$run/summary.md"
            fi
        done
    done
    printf '\n== benches (each toolchain judged by its own rows; never pooled) ==\n'
    for dir in "${dirs[@]}"; do
        for shape in $shapes; do
            printf '%s %s: %s\n' "${dir##*/}" "$shape" "$(tail -n 1 "$dir/$shape/bench.out" 2> /dev/null)"
        done
    done
fi
(cd -- "$out" && find . -type f ! -name sha256.txt -print0 | sort -z | xargs -0 sha256sum > sha256.txt)
exit "$status"
