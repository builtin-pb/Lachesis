#!/bin/bash
# build.sh OUT [VERSION...]: probe-<version>.cubin and its SASS, and the harness. Nothing here touches a GPU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$1; shift; mkdir -p "$out"; new=/usr/local/cuda-13.3
python3 "$here/plan.py" arms > "$out/arms.inc"
for v in "${@:-13.3}"; do
    c=/usr/local/cuda-$v; echo "$("$c/bin/ptxas" --version | tail -1)"
    "$c/bin/nvcc" -arch=sm_103a -O3 -std=c++17 -I"$out" -cubin "$here/probe.cu" -o "$out/probe-$v.cubin"
    "$new/bin/cuobjdump" -sass "$out/probe-$v.cubin" > "$out/probe-$v.sass"
done
g++ -O2 -Wall -std=c++20 -I"$new/include" -I"$here/../common" "$here/harness.cpp" -o "$out/harness" -L"$new/lib64/stubs" -lcuda
