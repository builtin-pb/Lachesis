#!/bin/bash
# ours fa4-own: build T118's library, then run every row (README.md) on the one GPU CUDA_VISIBLE_DEVICES names,
# each row one process (run.py) followed by the SASS audit (audit.py) of the kernels it compiled.
#   OUT=/abs/new/dir [SECONDS_PER_ROW=60] [ROWS="..."] go.sh
# PY: the Python with flash-attn-4 4.0.0b41 and CuTe DSL 4.8.1 (default: ml-testbed's environment, used read-only).
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${OUT:?set OUT to a new absolute directory}"
PY=${PY:-<env>
CUDA_HOME=${CUDA_HOME:-/usr/local/cuda-13.3}
SECONDS_PER_ROW=${SECONDS_PER_ROW:-60}
P133=/usr/local/cuda-13.3/bin/ptxas
P129=/usr/local/cuda-12.9/bin/ptxas
# A row is EDIT-SPIN-TOOLCHAIN[-SECONDS]: EDIT none or cal_P, cal_R, cal_E (edit.py), SPIN cycles after the moved
# arrive, TOOLCHAIN emb (the DSL's embedded ptxas, the production path), 133 or 129 (ptxas 13.3 or 12.9 through
# ptxas-wrap.sh), SECONDS the row's soak (default SECONDS_PER_ROW).
ROWS=${ROWS:-"none-0-emb-180 none-0-133 cal_P-0-133 cal_P-1024-133 cal_P-8192-133 cal_R-0-133 cal_R-1024-133 cal_R-8192-133 cal_E-0-133 cal_E-1024-133 cal_E-8192-133 none-0-129 cal_P-8192-129 cal_R-8192-129 cal_E-8192-129"}
export PYTHONDONTWRITEBYTECODE=1 CUDA_HOME
mkdir -p "$OUT"
"$CUDA_HOME/bin/nvcc" --version | tail -1 > "$OUT/nvcc.txt"
"$CUDA_HOME/bin/nvcc" -arch=sm_103a -O3 -shared -Xcompiler -fPIC -o "$OUT/libt118.so" "$here/t118.cu" || exit 1
"$CUDA_HOME/bin/cuobjdump" -sass "$OUT/libt118.so" > "$OUT/t118.sass"
nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv > "$OUT/gpu-before.txt"
for row in $ROWS; do
  IFS=- read -r edit spin tc secs <<< "$row"
  secs=${secs:-$SECONDS_PER_ROW}
  case $tc in emb) px=emb ;; 133) px=$P133 ;; 129) px=$P129 ;; *) echo "bad row $row"; exit 2 ;; esac
  d=$OUT/$row
  echo "== $row $(date -Is)"
  timeout -k 10 $((secs + 300)) "$PY" -I "$here/run.py" --row "$row" --edit "$edit" --spin "$spin" --ptxas "$px" --out "$d" \
    --t118 "$OUT/libt118.so" --seconds "$secs" > "$d.out" 2>&1
  echo "rc=$?" >> "$d.out"
  grep -E "^(check|marker|hook|compiled|total|t118 clusters)|rc=|Error|error|Traceback" "$d.out" | grep -v UserWarning
  if [ "$tc" = emb ]; then
    for c in "$d"/dump/*.cubin; do "$CUDA_HOME/bin/cuobjdump" -sass "$c" > "${c%.cubin}.sass"; done
    for s in "$d"/dump/*.sass; do python3 -I "$here/audit.py" none "$s" > "$s.audit"; tail -1 "$s.audit"; done
  else
    for s in "$d"/archive/ref-*-none.sass; do python3 -I "$here/audit.py" none "$s" > "$s.audit"; tail -1 "$s.audit"; done
    if [ "$edit" != none ]; then
      for s in "$d"/archive/test-*-"$edit".sass; do
        k=$(basename "$s" | sed "s/^test-\(.*\)-$edit.sass/\1/")
        python3 -I "$here/audit.py" "$edit" "$s" "$d/archive/ref-$k-none.sass" > "$s.audit"; tail -2 "$s.audit"
      done
    fi
  fi
done
nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv > "$OUT/gpu-after.txt"
echo "== done $(date -Is)"
