#!/bin/bash
# run.sh OUT: the record's run (T1740), about an hour on the two GPUs the board gives (CUDA_VISIBLE_DEVICES; first the writer's):
#   build.sh OUT 13.3 12.9; bus run --gpus I,J --hours 2 --kind benchmark-timing --note ... --log OUT/run.log -- "run.sh OUT"
# Results in OUT/run; table.py sums them, audit.py reads the machine code.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; mkdir -p run; c=/usr/local/cuda-13.3
nvidia-smi --query-gpu=index,memory.used,utilization.gpu,driver_version --format=csv; date
# PTX 9.4's directed alias fences: no ptxas here takes them, the driver's JIT does
"$c/bin/nvcc" -arch=sm_103a -O3 -std=c++17 -DPTX94 --diag-suppress=128 -ptx "$here/probe.cu" -o directed.ptx 2> /dev/null
sed -i 's/^\.version .*/.version 9.4/' directed.ptx
g++ -O2 -std=c++17 -I"$c/include" -I"$here/../common" "$here/../overlap-order/message-harness.cpp" -o jit -L"$c/lib64/stubs" -lcuda -lpthread
./jit jit directed.ptx directed-jit.cubin
for p in "two-gpu 100" "one-gpu 200" "cost 100" "directed 200" "one-location 40"; do python3 "$here/plan.py" $p > "${p% *}.plan"; done
go() { local s=$SECONDS; timeout "$1" ./harness "$2.cubin" "$3.plan" "$4" 0 "$5" "$6" > "run/$7.txt" 2>&1; echo "$7 exit $? $((SECONDS-s)) s"; }
go 300 probe-13.3 cost one 0 1 cost-one-gpu-13.3
go 300 probe-13.3 cost two 1 1 cost-two-13.3
seed=100
for v in 13.3 12.9; do
    go 900 probe-$v one-gpu one 0 $((++seed)) one-gpu-$v
    for m in one two; do go 1500 probe-$v two-gpu $m 1 $((++seed)) two-gpu-$m-$v; done
done
for v in 13.3 12.9; do
    go 900 probe-$v one-location one 0 $((++seed)) one-location-one-gpu-$v
    for m in one two; do go 900 probe-$v one-location $m 1 $((++seed)) one-location-$m-$v; done
done
for m in one two; do go 300 directed-jit directed $m 1 $((++seed)) directed-$m-jit; done
nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv; date
