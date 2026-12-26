#!/usr/bin/env bash
# ours (T1543): builds test.cu under each toolchain (sm_103a SASS kept; the jit build is compute_103a PTX, its
# cubin made by the driver through ../xcta-proxy-fence/jitdump.cpp), dumps sm_100a SASS (not run), and runs every row.
# OUT (a new absolute directory), LAUNCHES (default 300), ROWSEL (a row substring), TOOLCHAINS (default "13.3 12.9 jit"), SASS_ONLY (default
# "13.0 13.1 13.2": offline SASS only), ROW_CAP seconds per process (default 240), BUILD_ONLY=1 to stop after builds.
set -u
here=$(cd "$(dirname "$0")" && pwd)
: "${OUT:?set OUT to a new absolute directory}"
L=${LAUNCHES:-300}
mkdir -p "$OUT"
for tc in ${TOOLCHAINS:-13.3 12.9 jit} ${SASS_ONLY-13.0 13.1 13.2}; do
    d=$OUT/$tc
    mkdir -p "$d"
    if [[ $tc == jit ]]; then cu=/usr/local/cuda-13.3; gen="-gencode arch=compute_103a,code=compute_103a"
    else cu=/usr/local/cuda-$tc; gen="-gencode arch=compute_103a,code=sm_103a"; fi
    if [[ ! -x $d/test ]]; then
        "$cu/bin/nvcc" --version | tail -2 > "$d/toolchain.txt"
        "$cu/bin/nvcc" -O3 $gen -o "$d/test" "$here/test.cu" -lcuda > "$d/build.txt" 2>&1 || { echo "build failed: $tc"; continue; }
        if [[ $tc == jit ]]; then
            (cd "$d" && "$cu/bin/cuobjdump" -xptx all test > /dev/null && mv ./*.ptx test.ptx)
            g++ -O2 -std=c++17 -I"$cu/include" -I"$here/../common" "$here/../xcta-proxy-fence/jitdump.cpp" \
                -o "$d/jitdump" -L"$cu/lib64/stubs" -lcuda
        else
            "$cu/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
            "$cu/bin/nvcc" -O3 -gencode arch=compute_100a,code=sm_100a -cubin -o "$d/test-sm100a.cubin" "$here/test.cu" -lcuda \
                && "$cu/bin/cuobjdump" -sass "$d/test-sm100a.cubin" > "$d/test-sm100a.sass"
        fi
    fi
done
[[ ${BUILD_ONLY:-0} == 1 ]] && exit 0
for tc in ${TOOLCHAINS:-13.3 12.9 jit}; do
    d=$OUT/$tc
    [[ -x $d/test ]] || continue
    if [[ $tc == jit && ! -s $d/test.sass ]]; then
        "$d/jitdump" "$d/test.ptx" "$d/test.cubin" > "$d/jitdump.txt" 2>&1
        /usr/local/cuda-13.3/bin/cuobjdump -sass "$d/test.cubin" > "$d/test.sass"
    fi
    nvidia-smi --query-gpu=index,name,driver_version,memory.used,memory.total,utilization.gpu --format=csv,noheader \
        -i "${CUDA_VISIBLE_DEVICES:-0}" > "$d/gpu.txt"
    echo "CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-unset} LAUNCHES=$L $(date -Is)" >> "$d/gpu.txt"
    # the GPU's load sampled every second while the process runs (other members' jobs share it)
    timeout "$(( ${ROW_CAP:-240} + 10 ))s" nvidia-smi --query-gpu=timestamp,memory.used,utilization.gpu --format=csv,noheader \
        -i "${CUDA_VISIBLE_DEVICES:-0}" -l 1 > "$d/gpu-samples.txt" 2>&1 &
    sampler=$!
    start=$(date +%s)
    timeout --kill-after=5s "${ROW_CAP:-240}s" "$d/test" "$L" ${ROWSEL:-} > "$d/run.txt" 2>&1
    echo "toolchain $tc exit $? seconds $(( $(date +%s) - start ))" | tee -a "$OUT/status.txt"
    kill "$sampler" 2> /dev/null
    nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES:-0}" >> "$d/gpu.txt"
done
