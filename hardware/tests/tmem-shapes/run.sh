#!/usr/bin/env bash
# Build and run the tcgen05.ld / tcgen05.st / tcgen05.cp layout test (README.md) on the one GPU the caller makes visible:
#   CUDA_VISIBLE_DEVICES=<the B300 the board gives you> hardware/tests/tmem-shapes/run.sh <output directory outside the repository>
# Each toolchain in TOOLCHAINS (default: CUDA 13.3, then 12.9) is built and run in turn into OUT/<ptxas version>/:
# the binary, toolchain.txt, tmemshapes.sass (cuobjdump -sass of the binary that runs), sass-check.txt and <mode>.out per mode.
# Every kernel must hold its own tested instruction (sass_check below), else nothing runs.
# One mode per process, each capped at 60 s, so a fault in one cannot spoil another.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd -P)"
OUT="${1:?usage: run.sh <output directory outside the repository>}"
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to the one GPU the board gives you; run.sh chooses none}"
REPO="$(cd "$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || echo "$HERE")" && pwd -P)"
OUTP="$(realpath -m "$OUT")"
case "$OUTP/" in "$REPO"/*) echo "run.sh: $OUT is inside the repository; give a scratch directory" >&2; exit 2;; esac
mkdir -p "$OUTP"; OUT="$OUTP"

# Per kernel, the SASS of its tested instruction: shk<ld|st_SHAPE_xN_np|pk_sSPLIT> holds LDTM or STTM with the shape
# (.32x32b none, .16x64b .16dp64bit, .16x128b .16dp128bit, .16x256b .16dp256bit, .16x32bx2 both .16dp32bit_t0_t15 and
# .16dp32bit_t16_t31), .xN unless N is 1, and .PACK16BIT (ld) or .EXPAND16BIT (st) when packed; cpk<i> holds UTCCP.T.S
# with .4dp256bit, .2x64dp128bit_lw02_lw13, .2x64dp128bit_lw01_lw23, .128dp128bit, or nothing (.128x256b). Prints one
# line per kernel and fails unless all 123 kernels hold theirs.
sass_check() {
  awk '
    function want(name,   m, k, sh, n, pk, base, suf, s) {
      ntok = 0
      if (match(name, /(ld|st)_(32x32b|16x64b|16x128b|16x256b|16x32bx2)_x[0-9]+_(np|pk)_s[0-9]+/)) {
        split(substr(name, RSTART, RLENGTH), m, "_")
        k = m[1]; sh = m[2]; n = substr(m[3], 2); pk = m[4]
        base = k == "ld" ? "LDTM" : "STTM"
        suf = (n == 1 ? "" : ".x" n) (pk == "pk" ? (k == "ld" ? ".PACK16BIT" : ".EXPAND16BIT") : "")
        if (sh == "32x32b") tok[++ntok] = base suf
        else if (sh == "16x32bx2") { tok[++ntok] = base ".16dp32bit_t0_t15" suf; tok[++ntok] = base ".16dp32bit_t16_t31" suf }
        else { s = sh; sub(/^16x/, "", s); sub(/b$/, "bit", s); tok[++ntok] = base ".16dp" s suf }
      } else if (match(name, /cpk[I]Li[0-4]E/)) {
        s = substr(name, RSTART + 6, 1)
        tok[++ntok] = "UTCCP.T.S" (s == 0 ? ".4dp256bit" : s == 1 ? ".2x64dp128bit_lw02_lw13" :
                                   s == 2 ? ".2x64dp128bit_lw01_lw23" : s == 3 ? ".128dp128bit" : "")
      }
    }
    function close_fn(   i, ok, line) {
      if (fn == "") return
      ++nfn
      if (ntok == 0) { print "UNKNOWN " fn; bad++; return }
      ok = 1; line = ""
      for (i = 1; i <= ntok; ++i) { line = line " " tok[i]; if (!(tok[i] in seen)) ok = 0 }
      print (ok ? "OK      " : "MISSING ") fn ":" line
      if (!ok) bad++; else good++
    }
    /Function :/ { close_fn(); fn = $3; delete seen; want(fn); next }
    { for (i = 1; i <= NF; ++i) if ($i ~ /^(LDTM|STTM|UTCCP)/) seen[$i] = 1 }
    END { close_fn(); printf "kernels %d, holding their instruction %d, not %d\n", nfn, good, bad
          exit (bad == 0 && good == 123) ? 0 : 1 }
  ' "$1"
}

for TC in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  V="$("$TC/bin/ptxas" --version | sed -n 's/.*, V\([0-9.]*\)$/\1/p')"
  D="$OUT/${V:?cannot read the ptxas version of $TC}"; mkdir -p "$D"
  "$TC/bin/ptxas" --version > "$D/toolchain.txt"
  ( ulimit -v 134217728
    "$TC/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$D/tmemshapes" "$HERE/test.cu" )
  "$TC/bin/cuobjdump" -sass "$D/tmemshapes" > "$D/tmemshapes.sass"
  sass_check "$D/tmemshapes.sass" > "$D/sass-check.txt" \
    || { tail -n 1 "$D/sass-check.txt" >&2; echo "run.sh: a kernel of $D/tmemshapes lacks its tested instruction; see $D/sass-check.txt" >&2; exit 3; }
  MODES="$("$D/tmemshapes" | sed -n 's/^usage: tmemshapes <mode>; modes://p' || true)"
  [ -n "$MODES" ] || { echo "run.sh: $D/tmemshapes lists no modes" >&2; exit 3; }
  for m in $MODES; do
    rc=0; timeout 60 "$D/tmemshapes" "$m" > "$D/$m.out" 2>&1 || rc=$?
    echo "exit $rc" >> "$D/$m.out"
    grep '^VERDICT' "$D/$m.out" | sed "s/^/$V /" || echo "$V VERDICT $m FAIL [no verdict; exit $rc; see $D/$m.out]"
  done
done
