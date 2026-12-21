#!/usr/bin/env bash
# Build and run the gather4 / im2col placement and credit test (README.md) on the one GPU the caller makes visible:
#   CUDA_VISIBLE_DEVICES=<the B300 the board gives you> hardware/tests/tma-modes/run.sh <output directory outside the repository>
# Each toolchain in TOOLCHAINS (default: CUDA 13.3, then 12.9) is built and run in turn into OUT/<ptxas version>/:
# the binary, toolchain.txt, tmamodes.sass (cuobjdump -sass of the binary that runs), sass-check.txt and <mode>.out.
# Every kernel must hold its own tested copy (sass_check below), else nothing runs. One mode per process, each capped
# at 60 s; MODES="<mode> ..." runs only those (the host abandons a launch after 20 s; every device wait is bounded by %globaltimer).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd -P)"
OUT="${1:?usage: run.sh <output directory outside the repository>}"
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to the one GPU the board gives you; run.sh chooses none}"
REPO="$(cd "$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || echo "$HERE")" && pwd -P)"
OUTP="$(realpath -m "$OUT")"
case "$OUTP/" in "$REPO"/*) echo "run.sh: $OUT is inside the repository; give a scratch directory" >&2; exit 2;; esac
mkdir -p "$OUTP"; OUT="$OUTP"

# kcopy<K> must hold: K=0 UTMALDG.2D.GATHER4, 1 UTMALDG.4D.IM2COL, 2 UTMALDG.5D.IM2COL, 3 UTMASTG.4D.IM2COL,
# 4 UTMASTG.5D.IM2COL. Prints one line per kernel; fails unless all five hold theirs.
sass_check() {
  awk '
    BEGIN { want["0"] = "UTMALDG.2D.GATHER4"; want["1"] = "UTMALDG.4D.IM2COL"; want["2"] = "UTMALDG.5D.IM2COL"
            want["3"] = "UTMASTG.4D.IM2COL";  want["4"] = "UTMASTG.5D.IM2COL" }
    function close_fn() {
      if (fn == "") return
      if (k == "") { print "UNKNOWN " fn; bad++; return }
      if (seen) { print "OK      " fn ": " want[k]; good++ } else { print "MISSING " fn ": " want[k]; bad++ }
    }
    /Function :/ { close_fn(); fn = $3; k = ""; seen = 0
                   if (match(fn, /kcopyILi[0-4]E/)) k = substr(fn, RSTART + 8, 1); next }
    { for (i = 1; i <= NF; ++i) if (k != "" && $i == want[k]) seen = 1 }
    END { close_fn(); printf "kernels holding their copy %d, not %d\n", good, bad
          exit (bad == 0 && good == 5) ? 0 : 1 }
  ' "$1"
}

for TC in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  V="$("$TC/bin/ptxas" --version | sed -n 's/.*, V\([0-9.]*\)$/\1/p')"
  D="$OUT/${V:?cannot read the ptxas version of $TC}"; mkdir -p "$D"
  "$TC/bin/ptxas" --version > "$D/toolchain.txt"
  ( ulimit -v 134217728
    "$TC/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$D/tmamodes" "$HERE/test.cu" -lcuda )
  "$TC/bin/cuobjdump" -sass "$D/tmamodes" > "$D/tmamodes.sass"
  sass_check "$D/tmamodes.sass" > "$D/sass-check.txt" \
    || { tail -n 1 "$D/sass-check.txt" >&2; echo "run.sh: a kernel of $D/tmamodes lacks its tested copy; see $D/sass-check.txt" >&2; exit 3; }
  RUN="${MODES:-$("$D/tmamodes" | sed -n 's/^usage: tmamodes <mode>; modes://p' || true)}"
  [ -n "$RUN" ] || { echo "run.sh: $D/tmamodes lists no modes" >&2; exit 3; }
  for m in $RUN; do
    rc=0; timeout 60 "$D/tmamodes" "$m" > "$D/$m.out" 2>&1 || rc=$?
    echo "exit $rc" >> "$D/$m.out"
    grep '^VERDICT' "$D/$m.out" | sed "s/^/$V /" || echo "$V VERDICT $m FAIL [no verdict; exit $rc; see $D/$m.out]"
  done
done
