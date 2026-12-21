#!/usr/bin/env bash
# TRIFUZZ1's checker runs (README.md), after alu-diff's model.sh: `evtchk --time TIME` (default 60 s) over every litmus file of LITDIR,
# from Lachesis/ (REPO/Lachesis), 16 processes of 4 files each, each under `ulimit -v` 8 GB and a cap of 4 TIME + 240 s; the
# marks (one line per file: MARK FILE EXPECTATION VERDICT ...) go to MARKS. A file whose process hit the cap or died (a thread
# not created under the memory cap aborts evtchk) has none, and the rest of its batch is lost; the other batches go on.
# FLAGS go to evtchk too (the pre-run filter passes --full: a whole verdict on the program, not the first witness).
#   model.sh EVTCHK REPO LITDIR MARKS [FLAGS...]
set -euo pipefail
E=$1 R=$2 L=$(cd "$3" && pwd) M=$4
shift 4
case $M in /*) ;; *) M=$PWD/$M ;; esac
cd "$R/Lachesis"
ls "$L" | grep '\.litmus$' | sed "s|^|$L/|" | xargs -n 4 -P 16 sh -c 'ulimit -v 8388608; ulimit -c 0; timeout '$((4 * ${TIME:-60} + 240))' "$0" --time '${TIME:-60}' '"$*"' "$@"; true' "$E" > "$M" || true
echo "marks $(wc -l < "$M") of $(ls "$L" | grep -c '\.litmus$') files: $(cut -f1 "$M" | sort | uniq -c | tr '\n' ' ')"
