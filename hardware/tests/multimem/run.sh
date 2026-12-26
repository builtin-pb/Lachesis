#!/bin/bash
# run.sh OUT: the record's run (T1850-T1858) on the GPUs the board gives (CUDA_VISIBLE_DEVICES, three): first on two of them, then on all.
#   build.sh OUT 13.3 12.9; bus run --gpus I,J,K --hours 1 --kind benchmark-timing --note ... --log OUT/run.log -- "run.sh OUT"
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; mkdir -p run; all=$CUDA_VISIBLE_DEVICES; seed=100
nvidia-smi --query-gpu=index,memory.used,utilization.gpu,driver_version --format=csv; date
python3 "$here/plan.py" 200 async > 13.3.plan; python3 "$here/plan.py" 200 > 12.9.plan
echo "T1859.values v_values - 0 0 0 0 1" > values.plan
for v in 13.3 12.9; do for n in 2 3; do
    export CUDA_VISIBLE_DEVICES=$(cut -d, -f1-$n <<< "$all"); s=$SECONDS
    timeout 900 ./harness probe-$v.cubin $v.plan $((++seed)) > run/$n-gpus-$v.txt 2>&1; echo "$n GPUs $v exit $? $((SECONDS-s)) s"
    [[ $v = 13.3 ]] || continue
    for k in $(seq 1 100); do timeout 60 ./harness probe-$v.cubin values.plan $k; done > run/values-$n-gpus-$v.txt 2>&1    # T1859
done; done
nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv; date
