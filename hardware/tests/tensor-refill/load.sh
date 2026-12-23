#!/usr/bin/env bash
# The question and the late calibrations with a second process of ours on the same GPU (time-sliced with it), after go.sh:
# load.sh OUT SECONDS. The companion runs q_weak for the whole time in its own process. Output: OUT/<ptxas>/load.out.
cd "${1:?}"; s=${2:-60}; rc=0
for tag in 13.3.73 12.9.86; do
    ./harness 1024 $tag/q_weak.cubin 32 $((7 * s + 15)) > $tag/companion.out 2>&1 & c=$!
    sleep 12
    timeout -k 5 1200 ./harness 1024 $tag/g_geom.cubin 32 $((s / 4 + 1)) $tag/c_late4.cubin 32 $((s / 2 + 1)) \
        $tag/c_late2.cubin 32 $s $tag/c_late1.cubin 32 $s $tag/q_kernel.cubin 32 $((3 * s / 2)) \
        $tag/q_weak.cubin 32 $((3 * s / 2)) > $tag/load.out 2>&1 || rc=1
    kill $c 2> /dev/null; wait $c 2> /dev/null
done
exit $rc
