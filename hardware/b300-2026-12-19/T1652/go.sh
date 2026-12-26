#!/usr/bin/env bash
# T1652: E-pair-scope's .release.cluster/.acquire.cluster against PTX's relaxed tcgen05 hand-off, timed on the whole
# fa4-clc-causal-2cta by hardware/tests/cta2-whole's harness. Read README.md first. From the checkout root:
#   ASSEMBLE_ONLY=1 OUT=/abs/new/dir hardware/b300-2026-12-19/T1652/go.sh   # preflight, no GPU
#   CUDA_VISIBLE_DEVICES=<one B300> OUT=/abs/new/dir hardware/b300-2026-12-19/T1652/go.sh
# cta2-whole's go.sh with these arms (PS RX DF CAL; the harness adds R): per ptxas release in RELEASES (default 13.3
# 12.9), into OUT/<ptxas version>/, each arm's PTX by this directory's edit.py, assembled for sm_103a with -v,
# disassembled, audited against PS by this directory's audit.py; any failure stops before GPU work. Then per toolchain
# and shape (SHAPES, default production witness f4k f8k), cta2-whole's harness.cpp, built unchanged against this
# directory's cta2-launch/launches.hpp, run with B=PS (the harness's base arm is named B), ROUNDS rounds (default 400),
# with an nvidia-smi sampler, and cta2-whole's price.py.
set -euo pipefail
export LC_ALL=C CUDA_CACHE_DISABLE=1 CUDA_DISABLE_PTX_JIT=1 CUDA_DEVICE_ORDER=PCI_BUS_ID

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo=$(cd -- "$here/../../.." && pwd -P)
whole=$repo/hardware/tests/cta2-whole
kernel=$repo/kernels/in-scope/fa4-clc-causal-2cta.ptx
releases=${RELEASES:-13.3 12.9}
shapes=${SHAPES:-production witness f4k f8k}
rounds=${ROUNDS:-400}
kill=${KILL:-300}
arch=sm_103a
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
arms=(PS RX DF CAL)

die() { printf 'T1652: %s\n' "$*" >&2; exit 1; }
[[ ${ASSEMBLE_ONLY:-0} == 1 || -n ${CUDA_VISIBLE_DEVICES:-} ]] || die 'set CUDA_VISIBLE_DEVICES to one B300'
[[ -n ${OUT:-} ]] || die 'set OUT to a new or empty directory'
mkdir -p -- "$OUT"
[[ -z $(ls -A -- "$OUT") ]] || die 'OUT must name a new or empty directory'
out=$(cd -- "$OUT" && pwd -P)
echo "Results: $out"
git -C "$repo" rev-parse HEAD > "$out/head.txt" 2>/dev/null || true
(cd "$repo" && sha256sum kernels/in-scope/fa4-clc-causal-2cta.ptx) > "$out/kernel.sha256"

dirs=()
for release in $releases; do
    bin=/usr/local/cuda-$release/bin
    version=$("$bin/ptxas" --version | sed -n 's/.*V\([0-9.]*\)$/\1/p')
    [[ -n $version && -x $bin/cuobjdump ]] || die "no ptxas or cuobjdump of release $release"
    dir=$out/$version
    mkdir -p -- "$dir"
    dirs+=("$dir")
    "$bin/ptxas" --version > "$dir/ptxas.version"
    printf '\n== ptxas %s ==\n' "$version"
    pids=()
    for arm in "${arms[@]}"; do
        python3 -I -B "$here/edit.py" "$arm" "$kernel" "$dir/$arm.ptx" "$dir/$arm.sites" > /dev/null || die "edit.py $arm"
        ( /usr/bin/time -f "$arm ptxas %e s" "$bin/ptxas" -O3 -v -arch="$arch" "$dir/$arm.ptx" -o "$dir/$arm.cubin" \
              > "$dir/$arm.ptxas.log" 2>&1 && "$bin/cuobjdump" -sass "$dir/$arm.cubin" > "$dir/$arm.sass" ) &
        pids+=($!)
    done
    for i in "${!pids[@]}"; do wait "${pids[$i]}" || die "ptxas or cuobjdump $version on ${arms[$i]} ($dir/${arms[$i]}.ptxas.log)"; done
    for arm in "${arms[@]}"; do
        rc=0
        python3 -I -B "$here/audit.py" "$arm" "$dir/$arm.sass" "$dir/PS.sass" "$dir/$arm.ptxas.log" "$dir/PS.ptxas.log" \
            > "$dir/$arm.audit" || rc=$?
        printf '%s %s: %s; %s; %s\n' "$version" "$arm" "$(head -n 1 "$dir/$arm.audit")" \
            "$(grep -m1 -o 'Used [0-9]* registers' "$dir/$arm.ptxas.log" || echo 'registers ?')" "$(tail -n 1 "$dir/$arm.ptxas.log")"
        (( rc == 0 )) || { grep '^FAIL' "$dir/$arm.audit"; die "$version $arm's audit failed: no GPU work"; }
    done
    python3 -I -B "$here/sites.py" "$dir" > "$dir/sites.txt" || die "sites.py $version"
done

status=0
if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
    work=$out/harness
    mkdir -p -- "$work"
    "${CXX:-g++}" -O2 -std=c++17 -Wall -Wextra -pthread -I"$cuda/include" -I"$here/cta2-launch" "$whole/harness.cpp" \
        -o "$work/harness" -L"$cuda/lib64/stubs" -lcuda > "$work/build.log" 2>&1 || { cat "$work/build.log"; die 'harness build failed'; }
    gpu=${CUDA_VISIBLE_DEVICES%%,*}
    for dir in "${dirs[@]}"; do
        for shape in $shapes; do
            run=$dir/$shape
            mkdir -p -- "$run"
            printf '\n== %s %s ==\n' "${dir##*/}" "$shape"
            nvidia-smi -i "$gpu" --query-compute-apps=pid,used_memory --format=csv,noheader > "$run/apps.txt" 2>&1 || true  # no names: they carry paths
            nvidia-smi -i "$gpu" --query-gpu=timestamp,clocks.sm,power.draw,temperature.gpu,utilization.gpu,memory.used,clocks_event_reasons.active \
                --format=csv,noheader -lms 500 > "$run/gpu.csv" 2>&1 &
            sampler=$!
            rc=0
            timeout --kill-after=5s "${kill}s" "$work/harness" "$shape" "$rounds" "$run/timing.csv" "$run/checks.txt" \
                "B=$dir/PS.cubin" "RX=$dir/RX.cubin" "DF=$dir/DF.cubin" "CAL=$dir/CAL.cubin" > "$run/bench.out" 2>&1 || rc=$?
            kill "$sampler" 2> /dev/null || true; wait "$sampler" 2> /dev/null || true
            printf 'bench_exit=%s\n' "$rc" >> "$run/bench.out"
            cat "$run/bench.out" "$run/checks.txt" 2> /dev/null || true
            (( rc == 0 )) || status=1
            if [[ -s $run/timing.csv ]]; then
                python3 -I -B "$whole/price.py" "$run/timing.csv" "$run/checks.txt" "$run/bench.out" "$run/gpu.csv" \
                    > "$run/summary.md" || status=1
                cat "$run/summary.md"
            fi
        done
    done
fi
(cd -- "$out" && find . -type f ! -name sha256.txt -print0 | sort -z | xargs -0 sha256sum > sha256.txt)
exit "$status"
