#!/usr/bin/env bash
# Build and run the sub-byte tensor map test (README.md) on the one GPU the caller makes visible:
#   CUDA_VISIBLE_DEVICES=<the B300 the board gives you> hardware/tests/tma-subbyte/run.sh <output directory outside the repository>
# Each toolchain in TOOLCHAINS (default: CUDA 13.3, then 12.9) runs in turn into OUT/<ptxas version>/: the binary, its
# SASS, sass-check.txt (every kernel holds its copy, else nothing runs) and <mode>.out, one mode per process under 60 s.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd -P)"
OUT="$(realpath -m "${1:?usage: run.sh <output directory outside the repository>}")"
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to the one GPU the board gives you}"
case "$OUT/" in "$(git -C "$HERE" rev-parse --show-toplevel)"/*) echo "run.sh: give a scratch directory" >&2; exit 2;; esac
for TC in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  V="$("$TC/bin/ptxas" --version | sed -n 's/.*, V\([0-9.]*\)$/\1/p')"
  D="$OUT/${V:?cannot read the ptxas version of $TC}"; mkdir -p "$D"
  ( ulimit -v 134217728
    "$TC/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$D/tmasub" "$HERE/test.cu" -lcuda )
  "$TC/bin/cuobjdump" -sass "$D/tmasub" > "$D/tmasub.sass"
  # kcopy<K>: 0 UTMALDG.1D, 1 UTMALDG.2D, 2 UTMASTG.1D, 3 UTMASTG.2D, 4 UTMALDG.2D.GATHER4, 5 UTMALDG.4D.IM2COL, 6 UTMASTG.3D,
  # 7 UTMASTG.4D.IM2COL
  awk 'BEGIN { split("UTMALDG.1D UTMALDG.2D UTMASTG.1D UTMASTG.2D UTMALDG.2D.GATHER4 UTMALDG.4D.IM2COL UTMASTG.3D UTMASTG.4D.IM2COL", want, " ") }
       /Function :/ { fn = $3; k = match(fn, /kcopyILi[0-7]E/) ? substr(fn, RSTART + 8, 1) + 1 : 0 }
       k { for (i = 1; i <= NF; ++i) if ($i == want[k]) seen[k] = 1 }
       END { for (j = 1; j <= 8; ++j) { print (seen[j] ? "OK " : "MISSING ") want[j]; bad += !seen[j] } exit bad > 0 }' \
    "$D/tmasub.sass" > "$D/sass-check.txt" || { cat "$D/sass-check.txt" >&2; exit 3; }
  for m in ${MODES:-$("$D/tmasub" | sed -n 's/^usage: tmasub <mode>; modes://p' || true)}; do
    rc=0; timeout 60 "$D/tmasub" "$m" > "$D/$m.out" 2>&1 || rc=$?
    grep -E '^(SUM|VERDICT|READS|ENCODE|ROW (gather4|im2col|a16|edge|ends))' "$D/$m.out" | sed "s/^/$V /" || echo "$V VERDICT $m FAIL [no verdict; exit $rc]"
  done
done
