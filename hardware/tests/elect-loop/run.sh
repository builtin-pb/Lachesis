#!/usr/bin/env bash
# ours (T1474): elect.sync inside a runtime-bounded loop (K:c70-blackwell-gemm:1455-1646,
# K:triton-descriptor-sm100:935-972). Rows <form>_<row>: forms warp (bar.warp.sync, 32 threads), cta (bar.sync 0,
# 128 threads), arr (a two-stage mbarrier ring, 64 threads); rows q (the question) and the calibrations of
# probe.ptx.in: warp_nosync (second bar.warp.sync removed), warp_early (load above the store) (the warp rows are
# compiler-ordered: ptxas emits one NOP for each bar.warp.sync), cta_qp (cta_q with warp 0 spinning 1,000
# cycles after the head bar.sync), cta_late and cta_late_d2000 (store after the second bar.sync, behind 0 or 2,000
# cycles), cta_nopub and cta_nopub_p (second bar.sync removed, without and with cta_qp's spin), cta_qr (cta_q with warp 1
# spinning 1,000 cycles after the second bar.sync, before its loads), cta_nohead and cta_nohead_r (head bar.sync removed,
# without and with cta_qr's spin), arr_late_d<D> (FULL
# arrive before the store, D-cycle spin), arr_war_d<D> (bar.warp.sync, elect.sync and EMPTY arrive before the loads, D-cycle spin), arr_qr_d2000 (arr_war_d2000's twin, not matched in delay: the
# 2,000-cycle spin after the FULL wait, the EMPTY arrive in place). Each row prints result lines [stale, fresh, newer, form] per CTA per launch with their counts; the
# counts sum over the counting lanes (warp: the 31 lanes not elected; cta and arr: warp 1's 32 lanes).
source "$(dirname "$0")/../common/run.inc"
build_harness
trials=${TRIALS:-4096}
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
# form-name:row-name:form:mode:D:threads:PRE:LD
specs=${ROWS:-"warp:q:0:0:0:32:0:0 warp:nosync:0:1:0:32:0:0 warp:early:0:2:0:32:0:0 cta:q:1:0:0:128:0:0 cta:qp:1:0:0:128:1000:0 cta:late:1:1:0:128:0:0 cta:late_d2000:1:1:0:128:0:2000 cta:nopub:1:2:0:128:0:0 cta:nopub_p:1:2:0:128:1000:0 cta:qr:1:0:1000:128:0:0 cta:nohead:1:3:0:128:0:0 cta:nohead_r:1:3:1000:128:0:0 arr:q:2:0:0:64:0:0 arr:late_d0:2:1:0:64:0:0 arr:late_d2000:2:1:2000:64:0:0 arr:war_d0:2:3:0:64:0:0 arr:war_d2000:2:3:2000:64:0:0 arr:qr_d2000:2:4:2000:64:0:0"}
for spec in $specs; do
    IFS=: read -r fname rname form mode dl threads pre ld <<< "$spec"
    name="${fname}_$rname"
    prepare "$name" -DFORM=$form -DMODE=$mode -DD=$dl -DPRE=$pre -DLD=$ld -DTRIALS=$trials
    row "$name" "$blocks" "$threads" "$launches"
done
exit "$status"
