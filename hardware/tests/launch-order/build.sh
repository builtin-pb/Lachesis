#!/bin/bash
# build.sh OUT: order.cu by ptxas 13.3 and 12.9 and its host program, into OUT; then `OUT/order OUT/order13.3.cubin 400`, T2050 to T2054 in about 30 s
set -eu; here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; C=/usr/local/cuda-13.3
for v in 13.3 12.9; do /usr/local/cuda-$v/bin/nvcc -arch=sm_103a -O3 -std=c++17 -cubin "$here/order.cu" -o "$1/order$v.cubin"; done
g++ -O2 -std=c++17 -I$C/include "$here/order.cpp" -o "$1/order" -L$C/lib64/stubs -lcuda
