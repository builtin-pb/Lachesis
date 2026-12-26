#!/usr/bin/env bash
# ours (T1472): a CTA barrier inside a runtime-bounded loop (K:d06-triton-ln-bwd-lock:322-339). Rows
# <form>_<row>: forms bar (bar.sync 0) and barrier (barrier.sync 0); rows q (head barrier, lane k's store, publishing
# barrier, warp 1's load), qp (q with warp 0 spinning PRE cycles after the head barrier, so it arrives last), late
# (lane k's store after the publishing barrier; calibration), nopub (the publishing barrier removed; calibration),
# nohead (the head barrier removed; calibration for newer values). Each row prints result lines
# [stale, fresh, newer, k] per CTA per launch with their counts; k is the storing lane (0, 17, 31 by CTA index mod 3).
# Rows call the harness under ROW_CAP (default 120 s), as bar-lane-publish/run.sh does.
source "$(dirname "$0")/../common/run.inc"
build_harness
trials=${TRIALS:-8192}
launches=${LAUNCHES:-64}
blocks=${BLOCKS:-296}
row() {
    local name=$1 rc=0
    shift
    if [[ ${ASSEMBLE_ONLY:-0} != 1 ]]; then
        { [[ -z $prep_note ]] || echo "$prep_note"
          timeout --kill-after=2s "${ROW_CAP:-120}s" "$work/harness" "$input" "$cubin" "$@" || rc=$?
          echo "row_exit=$rc"; } > "$work/$name.out" 2>&1
        cat "$work/$name.out"
        if [[ -n ${SASS_DIR:-} ]]; then cp "$work/$name.out" "$SASS_DIR/${here##*/}-$name.out"; fi
        if (( rc != 0 )); then status=1; fi
    fi
    if [[ -s "$cubin" && -n ${SASS_DIR:-} ]]; then
        "$cuda/bin/cuobjdump" -sass "$cubin" > "$SASS_DIR/${here##*/}-$name.sass"
        cp "$cubin" "$SASS_DIR/${here##*/}-$name.cubin"
    fi
}
# form-name:row-name:form:mode:head:pre:ld:rd
specs=${ROWS:-"bar:q:0:0:1:0:0:0 bar:qp:0:0:1:1000:0:0 bar:qr:0:0:1:0:0:1000 bar:late:0:1:1:0:0:0 bar:late_d2000:0:1:1:0:2000:0 bar:nopub:0:2:1:0:0:0 bar:nopub_p:0:2:1:1000:0:0 bar:nohead:0:0:0:0:0:0 bar:nohead_r:0:0:0:0:0:1000 barrier:q:1:0:1:0:0:0 barrier:qp:1:0:1:1000:0:0"}
for spec in $specs; do
    IFS=: read -r fname rname form mode head pre ld rd <<< "$spec"
    name="${fname}_$rname"
    prepare "$name" -DFORM=$form -DMODE=$mode -DHEAD=$head -DPRE=$pre -DLD=$ld -DRD=$rd -DTRIALS=$trials
    row "$name" "$blocks" 128 "$launches"
done
exit "$status"
