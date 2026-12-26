#!/bin/bash
# run.sh OUT: the record's run (T1830) on the GPU the board gives (CUDA_VISIBLE_DEVICES), about 12 GB:
#   build.sh OUT 13.3 12.9; bus run --gpus I --hours 0.4 --kind benchmark-timing --note ... --log OUT/run.log -- "run.sh OUT"
# Results in OUT/run; table.py sums them, audit.py reads the machine code.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; mkdir -p run
nvidia-smi --query-gpu=index,name,memory.used,utilization.gpu,driver_version --format=csv; date
python3 "$here/plan.py" 2.5 > run.plan
for v in 13.3:21 12.9:22; do s=$SECONDS; timeout 900 ./harness "probe-${v%:*}.cubin" run.plan "${v#*:}" > "run/reedit-${v%:*}.txt" 2>&1; echo "reedit-${v%:*} exit $? $((SECONDS-s)) s"; done
nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv; date
