#!/bin/bash
# TMAP-PREFETCH: does cp.async.bulk.prefetch.tensor touch its box (README.md)?
# It runs on the GPU CUDA_VISIBLE_DEVICES names (refusing to run without it or beside an MPS daemon), writes only under
# OUT (a new directory it creates), and never connects to another machine.
set -euo pipefail

die() {
  echo "TMAP-PREFETCH: $*" >&2
  exit 1
}

[ -n "${CUDA_VISIBLE_DEVICES:-}" ] || die "CUDA_VISIBLE_DEVICES is unset or empty: set it to the GPU this may use"
export CUDA_DEVICE_ORDER=PCI_BUS_ID
BUS=$(nvidia-smi --query-gpu=pci.bus_id --format=csv,noheader -i "${CUDA_VISIBLE_DEVICES%%,*}") || BUS=
[[ $BUS =~ ^[0-9A-Fa-f]+:[0-9A-Fa-f]+:[0-9A-Fa-f]+\.[0-9A-Fa-f]+$ ]] || die "nvidia-smi gives no bus ID for GPU ${CUDA_VISIBLE_DEVICES%%,*}"
# Under MPS a deliberate fault could end other clients' work; without it each process's fault ends its own context.
if pgrep -f '^([^ ]*/)?nvidia-cuda-mps-control( |$)' > /dev/null; then die "an MPS control daemon is running"; fi
[ -n "${OUT:-}" ] || die "set OUT to a new directory for the results"
mkdir "$OUT" || die "OUT must name a new directory with an existing parent: $OUT"
OUT=$(cd "$OUT" && pwd -P)
cd "$(dirname "$0")"
H=$PWD
NVCC=${NVCC:-/usr/local/cuda-12.9/bin/nvcc}  # PTX ISA 8.8, which every ptxas from 12.9 reads
TOOLCHAINS=${TOOLCHAINS:-13.3 12.9 jit}      # a ptxas version under /usr/local/cuda-<v>, or jit (the driver's)
FULL=${FULL:-13.3}                           # the toolchain whose fault rows cover both map kinds and both ranks
PHASES=${PHASES:-fault race warm}
LAUNCHES=${LAUNCHES:-200}
WARM=${WARM:-64}
CUDA_HOME=${CUDA_HOME:-/usr/local/cuda-13.3}
B=$OUT/build
L=$OUT/logs
mkdir -p "$B" "$L" "$OUT/tmp"
export TMPDIR=$OUT/tmp CUDA_CACHE_DISABLE=1
exec > >(tee -a "$OUT/go.log") 2>&1

echo "== build $(date)"
"$NVCC" --version | tail -1
"$NVCC" -arch=sm_103a -ptx -O3 -std=c++17 "$H/tpf.cu" -o "$B/tpf.ptx"
"${CXX:-g++}" -O2 -std=c++17 -pthread -I"$CUDA_HOME/include" -I"$H/../common" "$H/harness.cpp" -o "$B/harness" \
  -L"$CUDA_HOME/lib64/stubs" -lcuda
module() {
  if [ "$1" = jit ]; then echo "$B/tpf.ptx"; else echo "$B/tpf-$1.cubin"; fi
}
for tc in $TOOLCHAINS; do
  [ "$tc" = jit ] && continue
  p=/usr/local/cuda-$tc/bin/ptxas
  [ -x "$p" ] || die "no ptxas $tc at $p"
  "$p" --version | tail -1
  "$p" -O3 -arch=sm_103a "$B/tpf.ptx" -o "$B/tpf-$tc.cubin"
  "/usr/local/cuda-$tc/bin/cuobjdump" -sass "$B/tpf-$tc.cubin" > "$L/tpf-$tc.sass"
done

# The kernel log's newest timestamp, before a run.
log_mark() {
  dmesg 2>/dev/null | sed -n 's/^\[ *\([0-9][0-9]*\.[0-9][0-9]*\)\].*/\1/p' | tail -n 1 || echo unreadable
}
# After a fault: the Xid lines logged since mark $2 for the process of log $1 (its `info pid=` line), as in tmap-bounds.
xid() {
  local klog
  if [ "$2" = unreadable ] || ! klog=$(dmesg 2>/dev/null); then
    echo " xid=unreadable"
    return
  fi
  python3 -I -B -c '
import re, sys
pid, since, bus = sys.argv[1], sys.argv[2], sys.argv[3].lower()
gpu = ":" + bus.split(":", 1)[-1].rsplit(".", 1)[0]
found = []
for line in sys.stdin.buffer.read().decode("utf-8", "replace").splitlines():
    t = re.match(r"\[\s*(\d+\.\d+)\]", line)
    if "Xid" not in line or (t and since and float(t[1]) <= float(since)):
        continue
    code = re.search(r"Xid \(([^)]*)\): (\d+)", line)
    number = code[2] if code else "?"
    if "pid=%s," % pid in line:
        entry = number
    elif re.search(r"pid=\x27?<unknown>", line) and code and code[1].lower().endswith(gpu):
        entry = "unknown-pid(%s)" % number
    else:
        continue
    at = re.search(r"@ (0x[\da-fA-F_]+)", line)
    found.append(entry + ("@" + at[1].replace("_", "") if at else ""))
print(" xid=" + (",".join(dict.fromkeys(found)) or "none"))' "$(sed -n 's/^info pid=//p' "$1")" "$2" "$BUS" <<< "$klog"
}
apps() {
  nvidia-smi --query-compute-apps=pid,used_memory --format=csv,noheader -i "$BUS" | paste -sd ';' - || true
}

# Fault rows: all under FULL (.param maps at both ranks, global maps at rank 3); elsewhere .param maps, every prefetch
# row at both ranks and the tile loads and tensormap prefetches at rank 3.
fault_rows() {  # $1 toolchain, $2 map kind
  "$B/harness" --list | while read -r row role ctl cal; do
    if [ "$1" = "$FULL" ] && [ "$2" = param ]; then echo "$row $role $ctl $cal"
    elif [ "$1" = "$FULL" ] && [[ $row == *.3d ]]; then echo "$row $role $ctl $cal"
    elif [ "$1" != "$FULL" ] && [ "$2" = param ] && { [[ $row == pf.* ]] || [[ $row == *.3d ]]; }; then echo "$row $role $ctl $cal"
    fi
  done
}
if [[ " $PHASES " == *" fault "* ]]; then
  R=$OUT/fault-results.txt
  : > "$R"
  for tc in $TOOLCHAINS; do
    m=$(module "$tc")
    d=$L/fault-$tc
    mkdir -p "$d"
    echo "== fault rows, toolchain $tc $(date +%T); other processes on the GPU: $(apps)"
    for kind in param global; do
      [ "$tc" != "$FULL" ] && [ "$kind" = global ] && continue
      while read -r row role ctl cal; do
        log=$d/$row.$kind.txt
        mark=$(log_mark)
        rc=0
        timeout -k 2 30 "$B/harness" fault "$m" "$row" "$kind" > "$log" 2>&1 || rc=$?
        o=$(grep -m1 '^outcome=' "$log" || echo "outcome=none(exit $rc)")
        x=
        if [[ $o != outcome=complete* ]]; then x=$(xid "$log" "$mark"); fi
        echo "$row role=$role${ctl:+ ctl=$ctl}${cal:+ cal=$cal} map=$kind tc=$tc | $o$x" | tee -a "$R"
        if [[ $o != outcome=complete* ]]; then
          h=$(timeout -k 2 30 "$B/harness" fault "$m" ld.twin-in.3d param 2>&1 | grep -m1 '^outcome=' || true)
          if [ "$h" != "outcome=complete check=ok" ]; then
            echo "stopped: the healthy load after $row ($kind, $tc) gave: $h" | tee -a "$R"
            break 3
          fi
        fi
      done < <(fault_rows "$tc" "$kind")
    done
  done
  # A question row's fault counts only beside its control completing check=ok and its calibration faulting with the
  # same error, in the same toolchain and map kind (under a reduced toolchain the rank-3 calibration stands for both).
  python3 -I -B - "$R" > "$OUT/fault-summary.txt" <<'PY'
import collections, re, sys
res = {}
lines = []
for line in open(sys.argv[1]):
    m = re.match(r'(\S+) role=(\S+)(?: ctl=(\S+))?(?: cal=(\S+))? map=(\S+) tc=(\S+) \| (outcome=\S+(?: check=\S+)?)', line)
    if not m:
        continue
    row, role, ctl, cal, kind, tc, out = m.groups()
    res[(row, kind, tc)] = out
    lines.append((row, role, ctl, cal, kind, tc, out))
def fault(o):
    m = re.match(r'outcome=(?:deferred-)?fault:(\S+)', o or '')
    return m and m[1]
for row, role, ctl, cal, kind, tc, out in lines:
    note = ''
    if role == 'q':
        c = res.get((ctl, kind, tc))
        k = res.get((cal, kind, tc)) if cal and cal != '-' else None
        if k is None and cal and cal != '-':
            k = res.get((cal.replace('.4d', '.3d'), kind, tc))
        calf = fault(k)
        if fault(out):
            ok = c == 'outcome=complete check=ok' and (cal == '-' or calf == fault(out))
            note = ' counted' if ok else ' uncounted(control %s, cal %s)' % (c, k)
        else:
            note = ' (control %s; calibration %s)' % (c, k)
    print(f'{row} {role} map={kind} tc={tc}: {out}{note}')
PY
  cat "$OUT/fault-summary.txt"
fi

if [[ " $PHASES " == *" race "* ]]; then
  seed=101
  for tc in $TOOLCHAINS; do
    echo "== race rows, toolchain $tc $(date +%T); other processes on the GPU: $(apps)"
    timeout -k 5 1200 "$B/harness" race "$(module "$tc")" "$LAUNCHES" "$seed" \
      q2_race cal2_l1 q3_pf q3_pf_late q3_nopf q3_cg cal3_early cal3_relaxed > "$OUT/race-$tc.txt" 2>&1 || echo "race $tc: exit $?"
    cat "$OUT/race-$tc.txt"
    seed=$((seed + 101))
  done
fi

if [[ " $PHASES " == *" warm "* ]]; then
  for tc in $TOOLCHAINS; do
    echo "== warm rows, toolchain $tc $(date +%T)"
    timeout -k 5 300 "$B/harness" warm "$(module "$tc")" "$WARM" > "$OUT/warm-$tc.txt" 2>&1 || echo "warm $tc: exit $?"
    cat "$OUT/warm-$tc.txt"
  done
fi

# The JIT's cubin (written by the harness) and every cubin's prefetch, tile-load and tensormap-cache instructions.
if [ -s "$B/tpf.ptx.jit.cubin" ]; then "$CUDA_HOME/bin/cuobjdump" -sass "$B/tpf.ptx.jit.cubin" > "$L/tpf-jit.sass"; fi
for s in "$L"/tpf-*.sass; do
  echo "== $(basename "$s")"
  grep -E 'Function :|UTMAPF|UTMALDG|UTMACCTL|CCTL\.E\.C\.LDCU' "$s" || true
done > "$OUT/sass-tma.txt"
(cd "$H" && sha256sum tpf.cu harness.cpp go.sh ../common/driver.hpp > "$OUT/sha256.txt")
(cd "$OUT" && sha256sum build/tpf.ptx build/*.cubin >> sha256.txt) || true
echo "== done $(date); other processes on the GPU: $(apps)"
