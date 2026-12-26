#!/usr/bin/env bash
# ours (T1473): a two-stage mbarrier pipeline in a runtime-bounded loop (K:c70-blackwell-gemm:715-791, :1455-1646).
# Rows <arm>_<row>: arms st (st.shared, then mbarrier.arrive.release.cta on FULL) and bulk (arrive.expect_tx, then a
# 16-byte cp.async.bulk completing on FULL); rows q (the question), late_d<D> (st: the FULL arrive moved before the
# store, behind a D-cycle spin), split (bulk: the copy completes on a separate SINK barrier, FULL gets a plain arrive),
# war_d<D> (the consumer's EMPTY arrive moved before its load, behind a D-cycle spin), qr_d<D> (war_d<D>'s twin, not matched in delay:
# the consumer spins D cycles after its FULL wait, then loads, then arrives on EMPTY), early_pd2000 (the consumer's load
# moved above its FULL wait, with the producer spinning 2,000 cycles after its EMPTY wait, so it lags); q_pd2000 is the
# question with that producer spin. Each row prints result lines [stale, fresh, newer, arm] per CTA per launch with their counts.
# The consumer's epoch store carries the per-CTA epoch across launches. Rows call the harness under ROW_CAP (120 s).
source "$(dirname "$0")/../common/run.inc"
build_harness
trials=${TRIALS:-2048}
launches=${LAUNCHES:-64}
blocks=${BLOCKS:-296}
(( blocks * trials <= 1048576 )) || { echo "BLOCKS * TRIALS exceeds the source table"; exit 2; }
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
# arm-name:row-name:arm:mode:D:PD
specs=${ROWS:-"st:q:0:0:0:0 st:q_pd2000:0:0:0:2000 st:late_d0:0:1:0:0 st:late_d2000:0:1:2000:0 st:war_d0:0:2:0:0 st:war_d2000:0:2:2000:0 st:qr_d2000:0:4:2000:0 st:early_pd2000:0:3:0:2000 bulk:q:1:0:0:0 bulk:q_pd2000:1:0:0:2000 bulk:split:1:1:0:0 bulk:war_d2000:1:2:2000:0 bulk:qr_d2000:1:4:2000:0 bulk:early_pd2000:1:3:0:2000"}
for spec in $specs; do
    IFS=: read -r aname rname arm mode dl pd <<< "$spec"
    name="${aname}_$rname"
    prepare "$name" -DARM=$arm -DMODE=$mode -DD=$dl -DPD=$pd -DTRIALS=$trials
    row "$name" "$blocks" 64 "$launches"
done
exit "$status"
