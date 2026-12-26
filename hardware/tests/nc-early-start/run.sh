#!/bin/bash
# run.sh OUT VERSION...: each build's rows, twice.
out=$1; shift
for i in 1 2; do for v in "$@"; do echo "== ptxas $v, run $i, $(date '+%F %T')"; "$out/probe-$v" 1000 || exit 1; done; done
