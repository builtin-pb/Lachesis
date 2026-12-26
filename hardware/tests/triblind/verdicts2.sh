#!/bin/bash
# usage: verdicts2.sh PROGDIR OUT.tsv [TIME_S] — ours: the checker's full verdict on every litmus file, PAR (default
# 24) at once, each under ulimit -v 64 GB and a wall-clock cap; the checker (EVTCHK) is never rebuilt for this job.
set -u
dir=$1; out=$2; t=${3:-120}
chk=${EVTCHK:?set EVTCHK to the checker}
ls "$dir"/*.litmus | xargs -P ${PAR:-24} -I{} bash -c 'ulimit -v 64000000; f={}; n=$(basename $f .litmus); r=$(timeout -k 10 $(( '"$t"' + 60 )) '"$chk"' --full --time '"$t"' $f 2>&1 | tr "\n" " "); echo -e "$n\t$?\t$r"' > "$out.tmp"
sort "$out.tmp" > "$out"; rm -f "$out.tmp"
