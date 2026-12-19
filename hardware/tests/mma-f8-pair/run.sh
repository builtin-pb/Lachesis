#!/usr/bin/env bash
# Build test.cu with each toolchain, save its SASS and the MMA and commit lines, then run every mode, one per process.
#   CUDA_VISIBLE_DEVICES=<the one GPU you hold on the agent-bus board> ./run.sh /abs/new/dir    (or OUT=/abs/new/dir ./run.sh)
#   ASSEMBLE_ONLY=1 builds and audits the SASS without touching a GPU.
#   TOOLCHAINS (default "/usr/local/cuda-13.3 /usr/local/cuda-12.9"): CUDA homes, built and run in turn.
# Output: $OUT/ptxas-<version>/{toolchain.txt,build.txt,test,test.sass,sass-excerpt.txt,<mode>.txt}.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-${OUT:-}}
[[ -n $OUT && $OUT == /* ]] || { echo 'give OUT, an absolute directory outside the repository' >&2; exit 2; }
repo=$(git -C "$here" rev-parse --show-toplevel 2>/dev/null) && repo=$(realpath "$repo")
out=$(realpath -m "$OUT")
if [[ -n ${repo:-} && ( $out == "$repo" || $out == "$repo"/* ) ]]; then echo 'OUT must lie outside the repository' >&2; exit 2; fi
if [[ ${ASSEMBLE_ONLY:-0} != 1 && -z ${CUDA_VISIBLE_DEVICES:-} ]]; then
  echo 'set CUDA_VISIBLE_DEVICES to the one GPU you hold; this script never chooses one' >&2; exit 2
fi
mkdir -p "$out"
status=0
for tc in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  ver=$("$tc/bin/ptxas" --version | sed -n 's/.*V\([0-9][0-9.]*\).*/\1/p' | tail -1)
  d=$out/ptxas-$ver
  mkdir -p "$d"
  { "$tc/bin/ptxas" --version; echo "nvcc $tc/bin/nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a"; } > "$d/toolchain.txt"
  if ! ( ulimit -v 134217728; timeout 600 "$tc/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a \
         -o "$d/test" "$here/test.cu" ) > "$d/build.txt" 2>&1; then
    echo "ptxas $ver: build failed, see $d/build.txt"; status=1; continue
  fi
  "$tc/bin/cuobjdump" -sass "$d/test" > "$d/test.sass"
  # The audit: each probe<G, KD> holds exactly one MMA of its form and one commit, and no other MMA or commit form:
  # KD 0 (f8f6f4) UTCQMMA, KD 1 (tf32) UTCHMMA, both operands gdesc; KD 2 (tf32, A in Tensor Memory) UTCHMMA with A a
  # tmem operand; .2CTA and UTCBAR.2CTA.MULTICAST for G 2, neither for G 1.
  grep -E 'Function :|UTC[A-Z0-9_.]*MMA|UTCBAR' "$d/test.sass" | sed 's/^ *//; s/ *\/\* 0x[0-9a-f]* \*\/ *$//' > "$d/sass-excerpt.txt"
  audit=$(awk '/Function :/ { f = ""; if (match($0, /probeILi[12]ELi[0-2]EE/)) f = substr($0, RSTART + 8, 1) substr($0, RSTART + 12, 1); next }
    f != "" && /UTC[A-Z0-9_.]*MMA/ { m = $0 ~ /UTCQMMA\.2CTA gdesc\[[^]]*\], gdesc/ ? "Q2" : $0 ~ /UTCQMMA gdesc\[[^]]*\], gdesc/ ? "Q1" :
        $0 ~ /UTCHMMA\.2CTA gdesc\[[^]]*\], gdesc/ ? "H2" : $0 ~ /UTCHMMA gdesc\[[^]]*\], gdesc/ ? "H1" :
        $0 ~ /UTCHMMA tmem\[[^]]*\], gdesc/ ? "T1" : "other"; mma[f, m]++; nm[f]++ }
    f != "" && /UTCBAR/ { b = $0 ~ /UTCBAR\.2CTA\.MULTICAST / ? "2" : $0 ~ /UTCBAR / ? "1" : "other"; bar[f, b]++; nb[f]++ }
    END { n = split("10 Q1 20 Q2 11 H1 21 H2 12 T1", w, " "); ok = 1; s = ""
          for (i = 1; i < n; i += 2) { f = w[i]; g = substr(f, 1, 1)
            good = mma[f, w[i + 1]] == 1 && nm[f] == 1 && bar[f, g] == 1 && nb[f] == 1; ok = ok && good
            s = s " probe<" g "," substr(f, 2, 1) ">: " w[i + 1] " " mma[f, w[i + 1]] + 0 " of " nm[f] + 0 " MMA, commit " bar[f, g] + 0 " of " nb[f] + 0 ";" }
          print "sass_check=" (ok ? "PASS" : "FAIL") s }' "$d/test.sass")
  echo "$audit" >> "$d/sass-excerpt.txt"
  echo "ptxas $ver: built; $audit"
  [[ $audit == sass_check=PASS* ]] || status=1
  [[ ${ASSEMBLE_ONLY:-0} == 1 ]] && continue
  for m in $("$d/test" --list); do
    timeout 180 "$d/test" "$m" > "$d/$m.txt" 2>&1
    rc=$?
    echo "exit $rc" >> "$d/$m.txt"
    echo "ptxas $ver: $(grep -m1 '^VERDICT' "$d/$m.txt" || echo "VERDICT $m NONE (exit $rc)")"
  done
done
exit $status
