#!/usr/bin/env bash
# Build test.cu with each toolchain, audit its SASS (every probe kernel's tensor instructions), then run every mode, one per process.
#   CUDA_VISIBLE_DEVICES=<the one GPU you hold on the agent-bus board> ./run.sh /abs/new/dir    (or OUT=/abs/new/dir ./run.sh)
#   ASSEMBLE_ONLY=1 builds and audits the SASS without touching a GPU; DRY=<alternative> runs every mode on the CPU with that
#   alternative's prediction in place of the hardware (no GPU; shows which alternatives each campaign separates).
#   TOOLCHAINS (default "/usr/local/cuda-13.3 /usr/local/cuda-12.9"): CUDA homes, built and run in turn.
# Output: $OUT/ptxas-<version>/{toolchain.txt,build.txt,test,test.sass,sass-ops.txt,<mode>.txt}.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-${OUT:-}}
[[ -n $OUT && $OUT == /* ]] || { echo 'give OUT, an absolute directory outside the repository' >&2; exit 2; }
repo=$(git -C "$here" rev-parse --show-toplevel 2>/dev/null) && repo=$(realpath "$repo")
out=$(realpath -m "$OUT")
if [[ -n ${repo:-} && ( $out == "$repo" || $out == "$repo"/* ) ]]; then echo 'OUT must lie outside the repository' >&2; exit 2; fi
if [[ ${ASSEMBLE_ONLY:-0} != 1 && -z ${DRY:-} && -z ${CUDA_VISIBLE_DEVICES:-} ]]; then
  echo 'set CUDA_VISIBLE_DEVICES to the one GPU you hold; this script never chooses one' >&2; exit 2
fi
mkdir -p "$out"
# The tensor instructions each probe kernel must hold, exactly (as both ptxas 13.3.73 and 12.9.86 compile them for sm_103a):
# the fp8 forms are two f16 HMMA.16816 after F2FP unpacking, the 4-bit forms two 8-bit IMMA after widening.
expected='
Op_k32_f32_e4m3_e4m3 HMMA.16816.F32 2
Op_k32_f32_e4m3_e5m2 HMMA.16816.F32 2
Op_k32_f32_e5m2_e4m3 HMMA.16816.F32 2
Op_k32_f32_e5m2_e5m2 HMMA.16816.F32 2
Op_k32_f16_e4m3_e4m3 HMMA.16816.F16 2
Op_k32_f16_e4m3_e5m2 HMMA.16816.F16 2
Op_k32_f16_e5m2_e4m3 HMMA.16816.F16 2
Op_k32_f16_e5m2_e5m2 HMMA.16816.F16 2
Op_k8_f32_f16 HMMA.1688.F32 1
Op_k8_f16_f16 HMMA.1688.F16 1
Op_k8_f32_bf16 HMMA.1688.F32.BF16 1
Op_k32_sat_s8_s8 IMMA.16832.S8.S8.SAT 1
Op_k32_sat_s8_u8 IMMA.16832.S8.U8.SAT 1
Op_k32_sat_u8_s8 IMMA.16832.U8.S8.SAT 1
Op_k32_sat_u8_u8 IMMA.16832.U8.U8.SAT 1
Op_k32_wrap_s8_s8 IMMA.16832.S8.S8 1
Op_k32_wrap_s8_u8 IMMA.16832.S8.U8 1
Op_k32_wrap_u8_s8 IMMA.16832.U8.S8 1
Op_k32_wrap_u8_u8 IMMA.16832.U8.U8 1
Op_k64_sat_s4_s4 IMMA.16832.S8.S8 2
Op_k64_sat_s4_u4 IMMA.16832.S8.U8 2
Op_k64_sat_u4_s4 IMMA.16832.U8.S8 2
Op_k64_sat_u4_u4 IMMA.16832.U8.U8 2
Op_k64_wrap_s4_s4 IMMA.16832.S8.S8 2
Op_k64_wrap_s4_u4 IMMA.16832.S8.U8 2
Op_k64_wrap_u4_s4 IMMA.16832.U8.S8 2
Op_k64_wrap_u4_u4 IMMA.16832.U8.U8 2
Op_m8k16_sat IMMA.16816.S8.S8.SAT 1
Op_m8k16_wrap IMMA.16816.S8.S8 1
Op_m8k32_sat IMMA.16816.S8.S8 2
Op_m8k32_wrap IMMA.16816.S8.S8 2
Op_m8n8k4_f64 DMMA.8x8x4 1'
status=0
for tc in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  ver=$("$tc/bin/ptxas" --version | sed -n 's/.*V\([0-9][0-9.]*\).*/\1/p' | tail -1)
  d=$out/ptxas-$ver
  mkdir -p "$d"
  { "$tc/bin/ptxas" --version; echo "nvcc $tc/bin/nvcc -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a"; } > "$d/toolchain.txt"
  if ! ( ulimit -v 134217728; timeout 600 "$tc/bin/nvcc" -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a \
         -o "$d/test" "$here/test.cu" ) > "$d/build.txt" 2>&1; then
    echo "ptxas $ver: build failed, see $d/build.txt"; status=1; continue
  fi
  "$tc/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
  # Per probe kernel: each tensor, conversion and add instruction and its count. The fp8 kernels' first HMMA must take
  # RZ as its accumulator (C enters through FADD/HADD2 afterwards), as test.cu's as-compiled alternative assumes.
  awk '/Function :/ { fn = $3; sub(/^_Z5probeI[0-9]*/, "", fn); sub(/EvPKj.*/, "", fn); first = 1; next }
       /[A-Z]MMA|F2FP|FADD|HADD2|DFMA/ { line = $0; sub(/^ *\/\*[0-9a-f]*\*\/ */, "", line); sub(/ *;.*$/, "", line)
         split(line, w, " "); op = (w[1] ~ /^@/) ? w[2] : w[1]; c[fn " " op]++
         if (op ~ /^HMMA\.16816/ && fn ~ /^Op_k32_f/ && first) { first = 0; if (line !~ /, RZ$/) bad = bad " " fn } }
       END { for (k in c) print k, c[k]; if (bad != "") print "FIRST_HMMA_NOT_RZ" bad }' "$d/test.sass" | sort > "$d/sass-ops.txt"
  missing=0
  while read -r k op n; do
    [[ -z $k ]] && continue
    grep -qx "$k $op $n" "$d/sass-ops.txt" || { echo "ptxas $ver: $k lacks exactly $n $op"; missing=1; }
  done <<< "$expected"
  others=$(grep -E ' [A-Z]MMA' "$d/sass-ops.txt" | while read -r k op n; do grep -qx "$k $op $n" <<< "$expected" || echo "$k $op $n"; done)
  if (( missing )) || [[ -n $others ]] || grep -q FIRST_HMMA_NOT_RZ "$d/sass-ops.txt"; then
    audit="sass_check=FAIL"; [[ -n $others ]] && echo "ptxas $ver: unexpected: $others"
  else audit="sass_check=PASS (32 probe kernels, each its expected tensor instructions; fp8 first HMMA on RZ)"; fi
  echo "$audit" >> "$d/sass-ops.txt"
  echo "ptxas $ver: built; $audit"
  [[ $audit == sass_check=PASS* ]] || status=1
  [[ ${ASSEMBLE_ONLY:-0} == 1 ]] && continue
  for m in $("$d/test" --list); do
    if [[ -n ${DRY:-} ]]; then timeout 600 "$d/test" "$m" --dry "$DRY" > "$d/$m.txt" 2>&1; else timeout 600 "$d/test" "$m" > "$d/$m.txt" 2>&1; fi
    rc=$?
    echo "exit $rc" >> "$d/$m.txt"
    echo "ptxas $ver: $(grep -m1 '^VERDICT' "$d/$m.txt" || echo "VERDICT $m NONE (exit $rc)")"
    grep -E '^(LAYOUT .*FAIL|FORM_RESULT|SEPARATION .*NOT_SEPARATED|TIMEOUT|CUDA_ERROR)' "$d/$m.txt" | sed "s/^/  [$ver] /"
  done
done
exit $status
