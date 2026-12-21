#!/usr/bin/env bash
# TRIFUZZ1's model side (README.md): `evtchk --time T` over every litmus file of LITDIR, batches of 100 files, P
# processes, each under `ulimit -v` 8 GB with one Lean thread. A batch whose process stopped early (a crash) leaves files
# unmarked; each is rerun alone, and one whose lone run prints no mark is marked CRASH with its last output line.
# Files MARKS already marks are skipped, so a stopped run resumes.
#   model.sh EVTCHK LITDIR MARKS [P=12] [T=30]
set -uo pipefail
E=$1 L=$2 M=$3 P=${4:-12} T=${5:-30}
cd "$L" || exit 2
ls | grep '\.litmus$' | sort > "$M.files"
touch "$M"
cut -f2 "$M" | sort > "$M.done"
comm -23 "$M.files" "$M.done" > "$M.todo"
export E T
xargs -a "$M.todo" -n 100 -P "$P" sh -c 'ulimit -v 8388608; LEAN_NUM_THREADS=1 timeout 1800 "$E" --time "$T" "$@" 2>/dev/null; true' sh >> "$M"
cut -f2 "$M" | sort > "$M.done"
comm -23 "$M.files" "$M.done" > "$M.left"
xargs -a "$M.left" -n 1 -P "$P" sh -c 'ulimit -v 8388608; out=$(LEAN_NUM_THREADS=1 timeout 600 "$E" --time "$T" "$1" 2>&1); case "$out" in PASS*|FAIL*|MISS*|REFUSED*|NOTCOV*) printf "%s\n" "$out" | grep -v "^INTERNAL";; *) printf "CRASH\t%s\t-\t%s\n" "$1" "$(printf "%s" "$out" | tail -1)";; esac; true' sh >> "$M"
echo "marks $(wc -l < "$M") of $(wc -l < "$M.files") files (rerun alone: $(wc -l < "$M.left")): $(cut -f1 "$M" | sort | uniq -c | tr '\n' ' ')"
