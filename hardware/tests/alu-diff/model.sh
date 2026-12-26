#!/usr/bin/env bash
# ours's model side (README.md): `evtchk` over every litmus file of LITDIR, 8 processes of 2,000 files each,
# each under `ulimit -v` 8 GB and a 30-minute cap; the marks (one line per file) go to MARKS.
#   model.sh EVTCHK LITDIR MARKS
set -euo pipefail
E=$1 L=$2 M=$3
cd "$L"
ls | grep '\.litmus$' | xargs -n 2000 -P 8 sh -c 'ulimit -v 8388608; timeout 1800 "$0" "$@"' "$E" > "$M"
echo "marks $(wc -l < "$M") of $(ls | grep -c '\.litmus$') files: $(cut -f1 "$M" | sort | uniq -c | tr '\n' ' ')"
