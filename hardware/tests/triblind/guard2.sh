#!/bin/bash
# usage: guard2.sh PROGDIR VERDICTS.tsv WORKDIR OUT.tsv [TIME_S] — ours's guard: for every file whose verdict says
# "outcome forbidden", the same program with its `final` set to the value the ordered run gives (the other value its
# location is written: v for mp, 0 for war), which must be admitted; a final no run can reach would otherwise read as a
# forbidden outcome. Same caps as verdicts2.sh (PAR at once, ulimit -v 64 GB); EVTCHK names the checker.
set -u
dir=$1; ver=$2; g=$3; out=$4; t=${5:-120}
chk=${EVTCHK:?set EVTCHK to the checker}
mkdir -p "$g"
awk -F'\t' '$6 ~ /outcome forbidden/ {print $1}' "$ver" | while read -r n; do
  python3 -c '
import sys, json, re
src = open(sys.argv[1]).read().split("\n")
side = json.load(open(sys.argv[2]))
out = []
for l in src:
    m = re.match(r"^final (\w+)(\+\d+)? = (\d+)$", l)
    if m:
        name, off, want = m.group(1), m.group(2) or "", int(m.group(3))
        other = [v for v in side["values"][name] if v != want]
        l = f"final {name}{off} = {other[0]}"
    out.append(l)
print("\n".join(out))' "$dir/$n.litmus" "$dir/$n.json" > "$g/$n.litmus"
done
ls "$g"/*.litmus 2>/dev/null | xargs -r -P ${PAR:-24} -I{} bash -c 'ulimit -v 64000000; f={}; n=$(basename $f .litmus); r=$(timeout -k 10 $(( '"$t"' + 60 )) '"$chk"' --time '"$t"' $f 2>&1 | tr "\n" " "); echo -e "$n\t$?\t$r"' | sort > "$out"
