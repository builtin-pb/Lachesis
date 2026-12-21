#!/usr/bin/env bash
# TRIFUZZ1's triage (README.md, Minimizing): every program file of MARKS (twins left out) that is not PASS is sliced at
# its row with the first toolchain that gave its result (`gen.py slice`), and each statement alone is decided; prints one
# line per such file: the file, its verdict, then each slice that is not PASS with its verdict and its statement (a slice
# whose batch a checker abort ended is decided alone; CRASH with the abort's message if it prints no mark).
#   triage.sh EVTCHK W MARKS > triage.tsv
set -uo pipefail
E=$1 W=$2 M=$3
here=$(cd "$(dirname "$0")" && pwd)
grep -v '\.x\.litmus' "$M" | grep -v '^PASS' | while IFS=$'\t' read -r mark file exp verdict rest; do
    f=$(basename "$file")
    p=${f%%.*}
    row=$(echo "$f" | cut -d. -f2)
    tag=$(awk -F'\t' -v f="$f" '$1==f {split($4, t, ","); print t[1]}' "$W/lit/index.tsv")
    [[ -n $tag ]] || { echo -e "$f\t$verdict\tno index entry"; continue; }
    d=$W/slice/$p.r$row.$tag
    [[ -d $d ]] || python3 -I -B "$here/gen.py" slice "$W" "$p" "$row" "$W/run/$tag/res" "$d" > /dev/null
    marks=$(cd "$d" && LEAN_NUM_THREADS=1 timeout 600 "$E" --time 30 *.litmus 2>/dev/null)
    for s in "$d"/*.litmus; do   # a slice an aborted run left unmarked is decided alone; CRASH if it prints no mark
        grep -qF "$(basename "$s")" <<< "$marks" && continue
        m=$(cd "$d" && LEAN_NUM_THREADS=1 timeout 600 "$E" --time 30 "$(basename "$s")" 2>&1 | grep -m1 -E '^(PASS|FAIL|MISS|REFUSED|NOTCOV)')
        marks+=$'\n'"${m:-CRASH	$(basename "$s")	-	$(cd "$d" && LEAN_NUM_THREADS=1 timeout 600 "$E" --time 30 "$(basename "$s")" 2>&1 | grep -m1 -i 'panic\|error' | tr '\t' ' ')}"
    done
    out=$(grep -v '^PASS' <<< "$marks" | grep . | while IFS=$'\t' read -r m2 f2 e2 v2 r2; do
        st=$(grep -v '^  mov\|^  setp.ne.u32 %pp[0-9]*, %ww63\|^  st.global\|^  selp.u32 %ww62' "$d/$(basename "$f2")" | sed -n '/^thread/,/^final/p' | sed -n '2,$p' | grep -v '^final' | tr -s ' ' | tr '\n' ' ')
        printf '%s: %s [%s]; ' "$(basename "$f2" .litmus)" "$v2" "$st"
    done)
    echo -e "$f\t$tag\t$verdict\t${out:-every statement PASS alone}"
done
