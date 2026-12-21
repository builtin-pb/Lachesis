#!/bin/bash
# T1670: build test.cu with nvcc/ptxas 13.3 and 12.9 for sm_103a, keeping each build's PTX and SASS.
# Usage: build.sh <build dir>
set -eu
here=$(cd "$(dirname "$0")" && pwd); B=${1:?usage: build.sh <build dir>}
for v in 13.3 12.9; do
  mkdir -p "$B/$v"
  /usr/local/cuda-$v/bin/ptxas --version | tail -1 > "$B/$v/ptxas.version"
  /usr/local/cuda-$v/bin/nvcc -O3 -std=c++17 -arch=sm_103a -keep -keep-dir "$B/$v" -o "$B/$v/test" "$here/test.cu"
  /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/$v/test" > "$B/$v/test.sass"
  find "$B/$v" -maxdepth 1 \( -name '*.ii' -o -name '*.cudafe*' -o -name '*.fatbin*' -o -name '*.module_id' -o -name '*.reg.c' -o -name '*.stub.c' -o -name '*.o' \) -delete
  echo "built $B/$v/test with $(cat "$B/$v/ptxas.version")"
done
