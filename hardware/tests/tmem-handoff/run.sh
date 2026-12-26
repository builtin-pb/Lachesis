#!/usr/bin/env bash
# ours: builds test.cu under each toolchain, keeps PTX, cubin and SASS, and runs every row. OUT (a new absolute
# directory), LAUNCHES per row (default 64), TOOLCHAINS (default "13.3 12.9 jit": a version names /usr/local/cuda-<v>;
# jit builds PTX only with CUDA 13.3 for the driver's JIT, and ../xcta-proxy-fence/jitdump.cpp writes the cubin that
# driver makes of the same PTX), ROW_CAP seconds per process (default 900), BUILD_ONLY=1 to stop after the builds,
# BLOCKED_DIAG=n to also run the -DBLOCKED=1 build (13.3 only) n times per row of BLOCKED_ROWS, one launch per process.
set -u
here=$(cd "$(dirname "$0")" && pwd)
: "${OUT:?set OUT to a new absolute directory}"
L=${LAUNCHES:-64}
mkdir -p "$OUT"
gen_off="-gencode arch=compute_103a,code=sm_103a"
for tc in ${TOOLCHAINS:-13.3 12.9 jit}; do
    d=$OUT/$tc
    mkdir -p "$d"
    if [[ $tc == jit ]]; then cu=/usr/local/cuda-13.3; gen="-gencode arch=compute_103a,code=compute_103a"
    else cu=/usr/local/cuda-$tc; gen=$gen_off; fi
    if [[ ! -x $d/test ]]; then
        "$cu/bin/nvcc" --version | tail -2 > "$d/toolchain.txt"
        "$cu/bin/nvcc" -O3 $gen -o "$d/test" "$here/test.cu" > "$d/build.txt" 2>&1 || { echo "build failed: $tc"; continue; }
        if [[ $tc == jit ]]; then
            (cd "$d" && "$cu/bin/cuobjdump" -xptx all test > /dev/null && mv ./*.ptx test.ptx)
            g++ -O2 -std=c++17 -I"$cu/include" -I"$here/../common" "$here/../xcta-proxy-fence/jitdump.cpp" \
                -o "$d/jitdump" -L"$cu/lib64/stubs" -lcuda
        else
            "$cu/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
        fi
    fi
    [[ ${BUILD_ONLY:-0} == 1 ]] && continue
    if [[ $tc == jit && ! -s $d/test.sass ]]; then
        "$d/jitdump" "$d/test.ptx" "$d/test.cubin" > "$d/jitdump.txt" 2>&1
        "$cu/bin/cuobjdump" -sass "$d/test.cubin" > "$d/test.sass"
    fi
    nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv,noheader > "$d/gpu.txt"
    echo "CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-unset} LAUNCHES=$L $(date -Is)" >> "$d/gpu.txt"
    start=$(date +%s)
    timeout --kill-after=5s "${ROW_CAP:-900}s" "$d/test" "$L" > "$d/run.txt" 2>&1
    echo "toolchain $tc exit $? seconds $(( $(date +%s) - start ))" | tee -a "$OUT/status.txt"
    nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader >> "$d/gpu.txt"
done
if [[ ${BLOCKED_DIAG:-0} -gt 0 && ${BUILD_ONLY:-0} != 1 ]]; then
    d=$OUT/blocked
    mkdir -p "$d"
    [[ -x $d/test ]] || /usr/local/cuda-13.3/bin/nvcc -O3 -DBLOCKED=1 $gen_off -o "$d/test" "$here/test.cu"
    for r in ${BLOCKED_ROWS:-wr_f0 rd_f0 wr_f1 rd_f1}; do
        for i in $(seq 1 "$BLOCKED_DIAG"); do
            timeout --kill-after=5s 60s "$d/test" 1 "$r" > "$d/run-$r-$i.txt" 2>&1
            echo "blocked $r $i exit $? $(grep -c 'unspecified launch failure' "$d/run-$r-$i.txt")" >> "$d/status.txt"
        done
    done
fi
