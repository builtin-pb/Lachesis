#!/bin/bash
# build.sh OUT [VERSION...]: probe-<version>.cubin and its SASS, probe-jit.ptx for the driver's JIT, and the harness. Nothing here touches a GPU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$1; shift; mkdir -p "$out"; new=/usr/local/cuda-13.3
for v in "${@:-13.3}"; do
    c=/usr/local/cuda-$v; "$c/bin/ptxas" --version | tail -1
    "$c/bin/nvcc" -arch=sm_103a -O3 -std=c++17 -cubin "$here/probe.cu" -o "$out/probe-$v.cubin"
    "$new/bin/cuobjdump" -sass "$out/probe-$v.cubin" > "$out/probe-$v.sass"
done
"$new/bin/nvcc" -arch=sm_103a -O3 -std=c++17 -ptx "$here/probe.cu" -o "$out/probe-jit.ptx"
g++ -O2 -Wall -std=c++17 -I"$new/include" "$here/harness.cpp" -o "$out/harness" -L"$new/lib64/stubs" -lcuda
