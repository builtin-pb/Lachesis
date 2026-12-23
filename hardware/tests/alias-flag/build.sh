#!/bin/bash
# build.sh OUT [VERSION...]: probe-<version>.cubin, its PTX and SASS, and the harness. Nothing here touches a GPU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); out=$1; shift; mkdir -p "$out"
for v in "${@:-13.3}"; do
    c=/usr/local/cuda-$v; echo "$("$c/bin/ptxas" --version | tail -1)"
    flags=(-arch=sm_103a -O3 -std=c++17 -Wno-deprecated-declarations --diag-suppress=128)
    "$c/bin/nvcc" "${flags[@]}" -ptx "$here/probe.cu" -o "$out/probe-$v.ptx" &
    "$c/bin/nvcc" "${flags[@]}" -cubin "$here/probe.cu" -o "$out/probe-$v.cubin"; wait
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$out/probe-$v.cubin" > "$out/probe-$v.sass"
done
g++ -O2 -Wall -std=c++17 -I/usr/local/cuda-13.3/include -I"$here/../common" "$here/harness.cpp" -o "$out/harness" -L/usr/local/cuda-13.3/lib64/stubs -lcuda -lpthread
