#!/usr/bin/env bash
# ours (T1471): rows <form>_<space>_<row>. Forms: bar (bar.sync 0, every thread at one site), barrier
# (barrier.sync 0 at one site), split (barrier.sync 0 with lane k at its own site), named (bar.sync 1, 64 joined by
# warps 0 and 1, each trial opened by bar.sync 0 of all four warps). Spaces: global, shared. Rows:
# q (the question: lane k's store, then the barrier), qf (q behind a 16-store backlog from all of warp 0), late
# (lane k's store after the barrier; calibration), lateg<n> (late, the reader's load behind a shared gate load after
# the barrier and n dependent mad steps), early (the reader's load above its barrier; calibration); named only:
# np (warp 2, outside the barrier, stores instead of warp 0; calibration), nps and npn (np with clock stamps,
# probe.ptx.in's STAMP=1 and 2). Each row prints result lines [stale, fresh, newer, k] per CTA per launch (nps and
# npn: the stamped layout in probe.ptx.in), with counts; k is the storing lane (0, 1, 17, 31 by CTA index mod 4).
# Rows call the harness directly under ROW_CAP (default 120 s), as bar-rounds/run.sh does (T1468: start-up on a
# loaded node passed run.inc's 15 s cap).
source "$(dirname "$0")/../common/run.inc"
build_harness
trials=${TRIALS:-8192}
launches=${LAUNCHES:-64}
blocks=${BLOCKS:-296}
pre=${PRE:-2000}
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
# form-name:row-name:form:mode:flood:gate[:np[:stamp]] (gate -1: none; np 1: warp 2, outside the named barrier,
# stores, FORM 3; stamp 1 or 2: the stamped layouts)
specs=${ROWS:-"bar:q:0:0:0:-1 bar:qf:0:0:1:-1 bar:late:0:1:0:-1 bar:lateg0:0:1:0:0 bar:lateg16:0:1:0:16 bar:lateg64:0:1:0:64 bar:early:0:2:0:-1 barrier:q:1:0:0:-1 split:q:2:0:0:-1 split:late:2:1:0:-1 named:q:3:0:0:-1:0 named:np:3:0:0:-1:1 named:nps:3:0:0:-1:1:1 named:npn:3:0:0:-1:1:2"}
for space in ${SPACES:-0 1}; do
    sname=global; [[ $space == 1 ]] && sname=shared
    for spec in $specs; do
        IFS=: read -r fname rname form mode flood gate np stamp <<< "$spec"
        name="${fname}_${sname}_$rname"
        prepare "$name" -DFORM=$form -DSPACE=$space -DMODE=$mode -DFLOOD=$flood -DGATE=$gate -DNP=${np:-0} -DSTAMP=${stamp:-0} -DTRIALS=$trials -DPRE=$pre
        row "$name" "$blocks" 128 "$launches"
    done
done
exit "$status"
