#!/usr/bin/env bash
# ours (T1469): builds test.cu under each toolchain, keeps PTX, cubin and SASS, audits the SASS (audit.py) and runs
# every row with 2-CTA clusters and with pairs in 4-CTA clusters. OUT (a new absolute directory), LAUNCHES per row
# (default 32), TOOLCHAINS (default "13.3 12.9 jit": a version names /usr/local/cuda-<v>; jit builds PTX only with
# CUDA 13.3 for the driver's JIT, and jitdump.cpp writes the cubin that driver makes of the same PTX), CSS (default
# "2 4"), ROW_CAP seconds per process (default 900).
set -u
here=$(cd "$(dirname "$0")" && pwd)
: "${OUT:?set OUT to a new absolute directory}"
L=${LAUNCHES:-32}
mkdir -p "$OUT"
nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv,noheader > "$OUT/gpu.txt"
echo "CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-unset} LAUNCHES=$L $(date -Is)" >> "$OUT/gpu.txt"
for tc in ${TOOLCHAINS:-13.3 12.9 jit}; do
    d=$OUT/$tc
    mkdir -p "$d"
    if [[ $tc == jit ]]; then cu=/usr/local/cuda-13.3; gen="-gencode arch=compute_103a,code=compute_103a"
    else cu=/usr/local/cuda-$tc; gen="-arch=sm_103a"; fi
    "$cu/bin/nvcc" --version | tail -2 > "$d/toolchain.txt"
    "$cu/bin/nvcc" -O3 $gen -o "$d/test" "$here/test.cu" > "$d/build.txt" 2>&1 || { echo "build failed: $tc"; continue; }
    if [[ $tc == jit ]]; then
        (cd "$d" && "$cu/bin/cuobjdump" -xptx all test > /dev/null && mv ./*.ptx test.ptx)
        g++ -O2 -std=c++17 -I"$cu/include" -I"$here/../common" "$here/jitdump.cpp" -o "$d/jitdump" \
            -L"$cu/lib64/stubs" -lcuda
        "$d/jitdump" "$d/test.ptx" "$d/test.cubin" > "$d/jitdump.txt" 2>&1
        "$cu/bin/cuobjdump" -sass "$d/test.cubin" > "$d/test.sass"
    else
        "$cu/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
    fi
    python3 "$here/audit.py" "$d/test.sass" > "$d/audit.txt"
    echo "toolchain $tc $(tail -1 "$d/audit.txt")" | tee -a "$OUT/status.txt"
    for cs in ${CSS:-2 4}; do
        start=$(date +%s)
        CS=$cs timeout --kill-after=5s "${ROW_CAP:-900}s" "$d/test" "$L" > "$d/run-cs$cs.txt" 2>&1
        echo "toolchain $tc cs $cs exit $? seconds $(( $(date +%s) - start ))" | tee -a "$OUT/status.txt"
        nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader >> "$OUT/gpu.txt"
    done
done
