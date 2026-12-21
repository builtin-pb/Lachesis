#!/usr/bin/env bash
# TRIFUZZ1's statement pool (README.md): every variant of `gen.py pool OUT` through each ptxas of PTXAS_LIST
# (`-arch=sm_103a`) and through the front end (`evtchk FILE.ptx` decodes only). Writes OUT/pool/marks.tsv (variant,
# one column per ptxas: ok or fail, then the front end's word) and OUT/pool/accept.tsv (the variants every ptxas and the
# front end accept: id, spelling index, immediates, statement).
#   pool.sh EVTCHK OUT "/usr/local/cuda-13.3/bin/ptxas /usr/local/cuda-12.9/bin/ptxas"
set -euo pipefail
E=$1 O=$2 L=$3
P=$O/pool
cut -f1 "$P/stmts.tsv" > "$P/ids"
cols=()
for tool in $L; do
    tag=$("$tool" --version | sed -n 's/.*release [0-9.]*, V\([0-9.]*\).*/\1/p')
    mkdir -p "$P/$tag"
    export tool tag P
    xargs -P 16 -I{} sh -c '"$tool" -O3 -arch=sm_103a "$P/ptx/{}.ptx" -o /dev/null > "$P/$tag/{}.err" 2>&1 && echo "{} ok" || echo "{} fail"' < "$P/ids" | sort > "$P/$tag.tsv"
    cols+=("$P/$tag.tsv")
    echo "$tag: $(grep -c ' ok' "$P/$tag.tsv") of $(wc -l < "$P/ids") assemble"
done
# the front end: one line per file (DECODED, REFUSED or NOTCOV, then the file)
(cd "$P/ptx" && ls | grep '\.ptx$' | xargs -n 1000 -P 8 sh -c 'ulimit -v 8388608; timeout 1800 "$0" "$@"' "$E") > "$P/front.txt" || true
awk '{n=$2; sub(/.*\//, "", n); sub(/\.ptx$/, "", n); print n, $1}' "$P/front.txt" | sort > "$P/front.tsv"
echo "front end: $(cut -d' ' -f2 "$P/front.tsv" | sort | uniq -c | tr '\n' ' ')"
join "${cols[0]}" "${cols[1]}" | join - "$P/front.tsv" | tr ' ' '\t' > "$P/marks.tsv"
awk -F'\t' 'NR==FNR { if ($2=="ok" && $3=="ok" && $4=="DECODED") a[$1]=1; next } ($1 in a)' "$P/marks.tsv" "$P/stmts.tsv" > "$P/accept.tsv"
echo "accepted by all: $(wc -l < "$P/accept.tsv")"
