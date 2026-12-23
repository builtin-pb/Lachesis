#!/usr/bin/env bash
# tensor-refill. OUT (a new absolute directory) receives OUT/<ptxas release>/<row>.{ptx,cubin,sass,audit}, the
# harness and run.sh. Assembles every row with each ptxas, checks its SASS (audit.py) and stops there; no GPU work. The
# GPU run is `run.sh SCALE` (all rows of each toolchain in one process; SCALE % of the seconds below), on device 0 of
# CUDA_VISIBLE_DEVICES, which the board's launcher sets. ROWS="name ..." keeps those rows alone; PTXAS_LIST names the
# assemblers. T1840: run1 the rows before the queue, run2 the c_queue*, q_queue* and q_relay rows, run3 q_relay_pair.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cuda=${CUDA_HOME:-/usr/local/cuda-13.3}
: "${OUT:?}"
[[ $OUT == /* && ! -e $OUT ]] || { echo "OUT must be a new absolute path" >&2; exit 2; }
rows=(  # name, seconds, defines
    "g_geom 15 WAIT=0 FENCES=1 ORDERED=1"
    "g_stale 8 WAIT=0 FENCES=1 ORDERED=1 DIVERT=1"
    "q_kernel 75 WAIT=0 FENCES=1"
    "q_weak 75 WAIT=1 FENCES=0"
    "q_kernel_128 20 WAIT=0 FENCES=1 CHAIN=128"
    "q_weak_128 20 WAIT=1 FENCES=0 CHAIN=128"
    "c_issue 12 WAIT=2 FENCES=1"
    "c_issue_nofence 12 WAIT=2 FENCES=0"
    "c_late16 8 WAIT=2 FENCES=1 LATE=16"
    "c_late12 8 WAIT=2 FENCES=1 LATE=12"
    "c_late10 8 WAIT=2 FENCES=1 LATE=10"
    "c_late8 8 WAIT=2 FENCES=1 LATE=8"
    "c_late7 8 WAIT=2 FENCES=1 LATE=7"
    "c_late6 8 WAIT=2 FENCES=1 LATE=6"
    "c_late4 25 WAIT=2 FENCES=1 LATE=4"
    "c_late2 25 WAIT=2 FENCES=1 LATE=2"
    "c_late1 25 WAIT=2 FENCES=1 LATE=1"
    "q_kernel_pf 10 WAIT=0 FENCES=1 PFENCE=1"
    # one multiply behind a queue of paired tcgen05.cp, and the question rows with the same queue (run2)
    "c_queue16_late1 8 WAIT=2 FENCES=1 LATE=1 CPQ=16"
    "c_queue12_late1 8 WAIT=2 FENCES=1 LATE=1 CPQ=12"
    "c_queue8_late1 8 WAIT=2 FENCES=1 LATE=1 CPQ=8"
    "c_queue6_late1 8 WAIT=2 FENCES=1 LATE=1 CPQ=6"
    "c_queue4_late1 8 WAIT=2 FENCES=1 LATE=1 CPQ=4"
    "q_queue16_kernel 60 WAIT=0 FENCES=1 LATE=1 CPQ=16"
    "q_queue16_weak 60 WAIT=1 FENCES=0 LATE=1 CPQ=16"
    "q_relay 10 WAIT=0 FENCES=1 RELAY=1"
    "q_relay_pair 10 WAIT=0 FENCES=1 RELAY=4"
)
if [[ -n ${ROWS:-} ]]; then
    kept=()
    for row in "${rows[@]}"; do [[ " $ROWS " == *" ${row%% *} "* ]] && kept+=("$row"); done
    rows=("${kept[@]}")
fi
mkdir -p "$OUT"
g++ -O2 -std=c++17 -Wall -I"$cuda/include" -I"$here/../common" "$here/harness.cpp" -o "$OUT/harness" -L"$cuda/lib64/stubs" -lcuda
status=0
{
    echo '#!/usr/bin/env bash'
    echo 'cd "$(dirname "$0")"; s=${1:-100}; rc=0'
    echo '# the GPU every 5 s: utilization, memory, processes on it (this run is one)'
    echo 'g=${CUDA_VISIBLE_DEVICES:-0}; nvidia-smi -i "$g" --query-gpu=name,driver_version --format=csv,noheader > gpu.out'
    echo 'while sleep 5; do echo "$(date +%T) $(nvidia-smi -i "$g" --query-gpu=utilization.gpu,memory.used --format=csv,noheader)" \'
    echo '  "processes=$(nvidia-smi -i "$g" --query-compute-apps=pid --format=csv,noheader | wc -l)"; done >> gpu.out & w=$!'
} > "$OUT/run.sh"
for tool in ${PTXAS_LIST:-/usr/local/cuda-13.3/bin/ptxas /usr/local/cuda-12.9/bin/ptxas}; do
    tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    mkdir "$OUT/$tag"
    line="timeout -k 5 1200 ./harness 1024"
    for row in "${rows[@]}"; do
        read -r name secs defs <<< "$row"
        read -r -a d <<< "$defs"
        stem=$OUT/$tag/$name
        g++ -E -P -x assembler-with-cpp -DTARGET=sm_103a "${d[@]/#/-D}" "$here/probe.ptx.in" > "$stem.ptx"
        "$tool" -O3 -arch=sm_103a "$stem.ptx" -o "$stem.cubin"
        "$cuda/bin/cuobjdump" -sass "$stem.cubin" > "$stem.sass"
        rc=0
        python3 -I -B "$here/audit.py" "$stem.sass" "${d[@]}" > "$stem.audit" || rc=$?
        echo "$tag $name $(head -n 1 "$stem.audit")"
        (( rc == 0 )) || status=1
        chain=32
        [[ $defs =~ CHAIN=([0-9]+) ]] && chain=${BASH_REMATCH[1]}
        line+=" $tag/$name.cubin $chain \$(( ($secs * s + 99) / 100 ))"
    done
    echo "$line > $tag/rows.out 2>&1 || rc=1" >> "$OUT/run.sh"
    # the price of the fences that order the refill by PTX's text without D-PLACE, launches interleaved
    timed=("base WAIT=0 FENCES=1" "one_fence WAIT=0 FENCES=1 PFENCE=1" "relay_release WAIT=0 FENCES=1 RELAY=1"
           "relay_restricted WAIT=0 FENCES=1 RELAY=2" "relay_pair WAIT=0 FENCES=1 RELAY=4" "relay_release_fill WAIT=0 FENCES=1 RELAY=3" "base_again WAIT=0 FENCES=1")
    line="timeout -k 5 300 ./harness time 200 1024"
    for row in "${timed[@]}"; do
        read -r name defs <<< "$row"
        read -r -a d <<< "$defs"
        stem=$OUT/$tag/t_$name
        g++ -E -P -x assembler-with-cpp -DTARGET=sm_103a "${d[@]/#/-D}" "$here/probe.ptx.in" > "$stem.ptx"
        "$tool" -O3 -arch=sm_103a "$stem.ptx" -o "$stem.cubin"
        "$cuda/bin/cuobjdump" -sass "$stem.cubin" > "$stem.sass"
        line+=" $tag/t_$name.cubin"
    done
    echo "$line > $tag/time.out 2>&1 || rc=1" >> "$OUT/run.sh"
done
echo 'kill $w; exit $rc' >> "$OUT/run.sh"
exit "$status"
