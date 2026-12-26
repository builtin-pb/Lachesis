#!/usr/bin/env bash
# ours (T1468): rows q_global, q_shared (the question) and cal_<space>_d<delay> (warp 0's store after its
# arrive, behind a spin). Each row prints result lines [stale, fresh, trials, 1] per CTA per launch, with their counts.
# Rows call the harness directly under ROW_CAP (default 120 s), as init-publication/run.sh calls it under its own cap:
# on a loaded node whole harness runs took 30-53 s, mostly start-up (T1468), past run.inc's 15 s row cap.
source "$(dirname "$0")/../common/run.inc"
build_harness
trials=${TRIALS:-1024}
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
for space in 0 1; do
    sname=global; [[ $space == 1 ]] && sname=shared
    prepare "q_$sname" -DSPACE=$space -DCAL=0 -DDELAY=0 -DTRIALS=$trials
    row "q_$sname" "$blocks" 128 "$launches"
    for delay in ${DELAYS:-0 2000}; do
        prepare "cal_${sname}_d$delay" -DSPACE=$space -DCAL=1 -DDELAY=$delay -DTRIALS=$trials
        row "cal_${sname}_d$delay" "$blocks" 128 "$launches"
    done
done
exit "$status"
