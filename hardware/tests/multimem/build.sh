#!/bin/bash
# build.sh OUT [VERSION...]: probe-<version>.cubin with its machine code, and the harness. Nothing here touches a GPU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$1; shift; mkdir -p "$out"
for v in "${@:-13.3}"; do
    c=/usr/local/cuda-$v; echo "$("$c/bin/ptxas" --version | tail -1)"
    new=(); [[ $v = 13.3 ]] && new=(-DPTX93)            # multimem.red.async is PTX 9.3
    "$c/bin/nvcc" -arch=sm_103a -O3 -std=c++17 --diag-suppress=128 "${new[@]}" -cubin "$here/probe.cu" -o "$out/probe-$v.cubin"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$out/probe-$v.cubin" > "$out/probe-$v.sass"
done
g++ -O2 -Wall -std=c++17 -I/usr/local/cuda-13.3/include -I"$here/../common" "$here/harness.cpp" -o "$out/harness" -L/usr/local/cuda-13.3/lib64/stubs -lcuda -lpthread
