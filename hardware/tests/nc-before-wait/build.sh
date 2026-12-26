#!/bin/bash
# build.sh OUT VERSION...: the probe with each toolkit's nvcc, and shapes.cu compiled; of each, the loads, waits, barriers and stores in order.
out=$1; shift; here=$(dirname "$(readlink -f "$0")"); mkdir -p "$out"
for v in "$@"; do
  "/usr/local/cuda-$v/bin/nvcc" -std=c++17 -O3 -arch=sm_103a -o "$out/probe-$v" "$here/probe.cu" || exit 1
  "/usr/local/cuda-$v/bin/nvcc" -std=c++17 -O3 -arch=sm_103a -cubin -o "$out/shapes-$v" "$here/shapes.cu" || exit 1
  for n in probe shapes; do
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$out/$n-$v" | awk '/Function :/{print $3} /ACQBULK|PREEXIT|LDG|BAR.SYNC|REDG|STG|BRA 0x[0-9a-f]* ;/{gsub(/\/\*[^*]*\*\//,""); gsub(/desc\[[A-Z0-9]*\]/,""); gsub(/  +/," "); print "   " $0}' > "$out/$n-$v.txt"
  done
done
