#!/bin/bash
# run.sh OUT: the record's run (T1860) on the GPU the board gives:
#   build.sh OUT 13.3 12.9; bus run --gpus I --hours 1.2 --kind benchmark-timing --note ... --log OUT/run.log -- "run.sh OUT"
# Results in OUT/run; table.py sums them, ../heard-then-early/audit.py reads the machine code.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; mkdir -p run
nvidia-smi --query-gpu=index,memory.used,utilization.gpu,driver_version --format=csv; date
python3 "$here/plan.py" 300 > run.plan
for m in probe-13.3.cubin probe-12.9.cubin probe-jit.ptx; do
    v=${m#probe-}; v=${v%.*}; s=$SECONDS; timeout 2400 ./harness $m run.plan probe-jit.cubin > "run/$v.txt" 2>&1; echo "$v exit $? $((SECONDS-s)) s"
done
nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv; date
