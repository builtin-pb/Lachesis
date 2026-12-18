#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -x .tools/lean-4.35.0-linux/bin/lake ]]; then
  export PATH="$PWD/.tools/lean-4.35.0-linux/bin:$PATH"
fi
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --gpu ) ]]; then
  echo "usage: bash check.sh [--gpu]" >&2
  exit 2
fi
lake build
lake env lean "$PWD/Tests.lean"
actual=$(.lake/build/bin/amdchk kernels/guarded.hex 3 33 17 4 4096)
[[ "$actual" == $'ok 1 stores\n4096 17 0 0' ]] || {
  echo "Unexpected checker output: $actual" >&2
  exit 1
}
echo "AMD proof and regression checks passed"

if [[ ${1:-} == --gpu ]]; then
  : "${HIP_VISIBLE_DEVICES:?Select one available GPU by KFD ordinal}"
  [[ "$HIP_VISIBLE_DEVICES" =~ ^[0-9]+$ ]] || { echo "Select one GPU" >&2; exit 2; }
  mkdir -p .work
  report=$(mktemp --suffix=.json .work/hardware-XXXXXX)
  launcher=()
  if [[ -n ${ROCM_LAUNCHER:-} ]]; then
    launcher=("$ROCM_LAUNCHER")
  fi
  "${launcher[@]}" python3 hardware/verify.py "$report"
  echo "GPU comparison passed. Report saved to AMD/$report"
fi
