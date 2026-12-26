#!/bin/bash
# MINITWIN1 build.sh: compile every central kernel's mini twin to PTX for sm_103a (c77 is compiled for sm_100a then
# retargeted by its recorded target-b300 edit), from this checkout (the replay uses the repository's tools).
# Needs nvcc 13.x (default /usr/local/cuda-13.0/bin/nvcc; NVCC=... or the first argument
# overrides), tar with xz, sha256sum. No GPU, no network. Each CUTLASS TU takes up to about 4 GB and a few minutes;
# JOBS (default 2) builds run at once. Writes out/<id>.ptx, out/<id>.log, out/summary.txt and out/replayed/<id>.ptx;
# the replayed files apply the repository's recorded edits and are compared byte-for-byte with EDITED.
#  - tu/<id>.cu: one translation unit per twin, named by the central kernel's id in kernels/in-scope/index.json. Each one's
#    header gives its source (file and lines at the pinned commit) and every knob changed from the full kernel.
#  - cutlass-91843b7-include.tar.xz: NVIDIA/cutlass 91843b71d90737e0a9b86f7d9df213cff5a3526f (v4.8.1) include/, HWPRICE3's
#    tarball (sha256 below); the corpus kernels were built from these headers.
#  - ex77/: the forward FMHA headers of that commit's examples/77_blackwell_fmha/{collective,kernel}/, unchanged.
#  - restage.hpp: replaces a CUTLASS sm100 mainloop's three ring depths (A/B, CLC response, accumulator).
#  - py/triton_twins.py and py/src/: the Triton and Gluon twins (d06, triton-descriptor-sm100, gluon-blocked-matmul,
#    gluon-pipelined), compiled by Triton itself from the pinned tutorial sources (see the script's header); matching
#    d06 E1-lane0st and descriptor setmaxnreg edits are applied after compilation; skipped when no Triton is importable.
#  - twin-specs.json: each twin's draft witness launch in the shared format (Lachesis/Tools/Corpus/specs/inscope-witnesses.json);
#    entry names, digests and dynamic shared memory sizes are filled in once the PTX exists.
# Each PTX keeps only its twin's entry as the kernel (the TU takes the entry's address to instantiate it).
set -euo pipefail
cd "$(dirname "$0")" || exit 1
H=$PWD; O=$H/out; mkdir -p $O
REPO=$(cd "$H/../../.." && pwd)
EDITED=${EDITED:-$H/edited}
NVCC=${1:-${NVCC:-/usr/local/cuda-13.0/bin/nvcc}}
for generated in "$O"/*.ptx "$O"/*.json "$O"/*.log "$O"/summary.txt; do
  [ -e "$generated" ] && rm -f "$generated"
done
rm -rf "$O/replayed"
echo "== MINITWIN1 build.sh $(date) on $(hostname)"; $NVCC --version | tail -2
sha256sum -c <<'EOF' || { echo 'the CUTLASS tarball is not HWPRICE3s'; exit 1; }
6be8133446a2b8d457b430508879df8b10e38d30f94e028b79d91dec6d73a8a2  cutlass-91843b7-include.tar.xz
EOF
tar -xJf cutlass-91843b7-include.tar.xz -C $O || { echo 'CUTLASS headers did not unpack'; exit 1; }
I=$O/cutlass/include
I480=$O/cutlass480/include
rm -rf "$O/cutlass480" && mkdir -p "$O/cutlass480"
cp -a "$I" "$I480"
sed -i '/__CUDA_ARCH__ == 1100/d' "$I480/cutlass/arch/reg_reconfig.h"
sed -i 's/#define CUTLASS_PATCH 1/#define CUTLASS_PATCH 0/' "$I480/cutlass/version.h"
sha256sum -c <<EOF || { echo 'the derived CUTLASS v4.8.0 headers do not match 098de2a6'; exit 1; }
acb7f7b0f0a55428337582c4df9bb5a43f2de0127178b023ba907f44cb8433c7  $I480/cutlass/arch/reg_reconfig.h
a9e73024238563e7bde88c55e6aa7e15b62555f1cfcaa349fc0cef0cf80ae05f  $I480/cutlass/version.h
EOF

# id and extra flags, one twin per line (c70 feeds C70ONE's reacquired PTX; c47 compiles against CUTLASS v4.8.0)
TWINS="c70-blackwell-gemm
cutlass-sm100-streamk
cutlass-sm100-fp8-amax
c92-moe-grouped-gemm
c47-ampere-streamk
c77-fmha-fwd -I$H/ex77"

build() {  # build ID [FLAGS...]: one twin to out/ID.ptx
  local id=$1; shift
  if [ "$id" = c70-blackwell-gemm ]; then
    local c70raw=$REPO/hardware/tests/c70one/out/c70-minitwin.ptx
    echo "14ad797703ac1ec3301878d89f530e69f58b510e2ac5658d234475d13e748978  $c70raw" | sha256sum -c - > $O/$id.log 2>&1 || {
      echo "$id FAILED: C70ONE reacquired twin PTX missing or hash mismatch"
      return 1
    }
    cp "$c70raw" "$O/$id.ptx"
    echo "$id ok (C70ONE): $(grep -cE '^\s*(\.(visible|weak)\s+)?\.entry' $O/$id.ptx) entry, $(wc -l < $O/$id.ptx) lines, sha256 $(sha256sum $O/$id.ptx | cut -c1-16)"
    grep -E '^\s*(\.(visible|weak)\s+)?\.entry' $O/$id.ptx | sed "s/^/  $id entry: /"
    return 0
  fi
  local arch=sm_103a
  local inc=$I
  [ "$id" = c77-fmha-fwd ] && arch=sm_100a
  [ "$id" = c47-ampere-streamk ] && inc=$I480
  if nice -n 19 $NVCC -ptx -arch=$arch -std=c++17 -O3 -DNDEBUG --expt-relaxed-constexpr -I$inc -I$H "$@" \
       tu/$id.cu -o $O/$id.ptx > $O/$id.log 2>&1; then
    if [ "$id" = c77-fmha-fwd ] && grep -q 'tcgen05\.ld\.red' $O/$id.ptx; then
      echo "$id FAILED: sm_100a compile still emitted tcgen05.ld.red"
      return 1
    fi
    echo "$id ok: $(grep -cE '^\s*(\.(visible|weak)\s+)?\.entry' $O/$id.ptx) entry, $(wc -l < $O/$id.ptx) lines, sha256 $(sha256sum $O/$id.ptx | cut -c1-16)"
    grep -E '^\s*(\.(visible|weak)\s+)?\.entry' $O/$id.ptx | sed "s/^/  $id entry: /"
  else
    echo "$id FAILED: $(grep -m3 -E 'error|Error' $O/$id.log | tr '\n' ' ')"
    return 1
  fi
}
export -f build; export NVCC I I480 H O REPO
echo "$TWINS" | xargs -P ${JOBS:-2} -L 1 bash -c 'build "$@"' _ > $O/summary.txt 2>&1

# Triton and Gluon twins (py/triton_twins.py): their compiler is Triton, not nvcc. TRITON_39_PY is a python3 with Triton 3.9.0
# for d06, TRITON_38_PY one with Triton 3.8.0 for the descriptor twin, and GLUON_PY one with Triton 3.7.1; each defaults to
# python3. A missing Triton is reported as SKIPPED, not as a failure of the nvcc builds.
pytwins() {  # pytwins PYTHON CASE...
  local py=$1; shift
  if $py -I -B -c 'import triton' 2>/dev/null; then
    TWIN_CC=${TWIN_CC:-103} $py -I -B py/triton_twins.py $H/py $O "$@" 2>&1 | grep -E ' (ok|FAILED)'
  else
    for c in "$@"; do echo "$c SKIPPED: $py has no triton"; done
  fi
}
pytwins ${TRITON_39_PY:-${TRITON_PY:-python3}} d06-triton-ln-bwd-lock >> $O/summary.txt
pytwins ${TRITON_38_PY:-${TRITON_PY:-python3}} triton-descriptor-sm100 >> $O/summary.txt
pytwins ${GLUON_PY:-python3} gluon-blocked-matmul gluon-pipelined >> $O/summary.txt

REPLAY=$O/replayed
mkdir -p "$REPLAY"
replay_status=0
for id in c70-blackwell-gemm cutlass-sm100-streamk cutlass-sm100-fp8-amax c92-moe-grouped-gemm c47-ampere-streamk c77-fmha-fwd; do
  if [ ! -f "$O/$id.ptx" ]; then
    echo "$id FAILED: compiler produced no PTX" >> $O/summary.txt
    replay_status=1
  fi
done
for id in d06-triton-ln-bwd-lock triton-descriptor-sm100 gluon-blocked-matmul gluon-pipelined; do
  if grep -q "^$id SKIPPED:" $O/summary.txt; then
    continue
  fi
  if ! grep -q "^$id ok:" $O/summary.txt || [ ! -f "$O/$id.ptx" ]; then
    echo "$id FAILED: compiler produced no PTX" >> $O/summary.txt
    replay_status=1
  fi
done
if ! python3 -I -B "$REPO/tools/kernels.py" twins "$O" "$REPLAY" >> $O/summary.txt; then
  echo "twin replay FAILED: repository edit tool" >> $O/summary.txt
  replay_status=1
fi
for raw in "$O"/*.ptx; do
  [ -f "$raw" ] || continue
  id=$(basename "$raw")
  if ! cmp -s "$REPLAY/$id" "$EDITED/$id"; then
    echo "$(basename "$raw" .ptx) FAILED: replay differs from $EDITED/$id" >> $O/summary.txt
    replay_status=1
  else
    echo "$(basename "$raw" .ptx) replay matches edited twin" >> $O/summary.txt
  fi
done
cat $O/summary.txt
if [ "$replay_status" -ne 0 ] || grep -q FAILED $O/summary.txt; then
  echo "== a build failed; logs in out/"
  exit 1
fi
echo "== done $(date)"
