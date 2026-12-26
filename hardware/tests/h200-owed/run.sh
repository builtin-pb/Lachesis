#!/bin/bash
# h200-owed/run.sh OUT GPU: every hardware test still owed on the H200 (sm_90a), in one command, run on the H200's node:
#
#     hardware/tests/h200-owed/run.sh /path/to/h200-owed 0
#
# OUT is a new directory for the results (one subdirectory per record) and GPU a PCI-ordered index of an idle H200. It
# builds each test with every nvcc installed among /usr/local/cuda-{13.3,12.9,13.0,13.1,13.2} for sm_90a and as
# compute_90a PTX for the driver's JIT (the newest of those nvcc front ends, or JITNVCC), one build at a time before any
# run, then runs the records below one after another and writes OUT/summary.txt (each run file's row lines and exit).
# Expected time: about 2 h 10 min (T1506 and T1507 add about 15 min, their hang rows 3 min; T1509 about 15 min, mostly restarts after its faulting rows). On the B300 (148 SMs) the same plans took about 1 h: T1476 2-5 min per build
# and plan, T1477 under 15 s, T1484 about 1 min, T1485 about 1 min 20 s, T1486 about 1 min 30 s, T1488 about 15 s
# and T1489 about 10 s per build; the H200 has 132 SMs and a lower clock, and each record's grid follows the SM count. T1487 (multicast
# try_cancel) is not here: cluster launch control needs sm_100 or later.
#
# What each result would mean (a "row" is a line `row NAME COUNT ...` of a run file; "fired" is a count above 0):
# - T1476 (peer-engine-cta-wait/test.cu): a peer CTA's bulk copy or bulk reduction into a CTA's shared memory, completing
#   on that CTA's barrier, read by the CTA's loads and bulk store after a .cta wait, no proxy fence (no MMA reader before
#   sm_100). Any stale question tile is the B300's order broken on the H200: the model's reading that a copy's writes
#   and complete-tx are performed in the barrier's CTA is then B300-only. 0 stale counts only beside the cal rows'
#   stale reads in the same file (the signal sent before the bytes landed).
# - T1477 (peer-engine-cta-wait/st-red.cu): the same with the receiver's own generic stores and reductions racing the
#   copy; read as T1476.
# - T1484 (bar-war/, ours row 1, D-BAR): warp 0's load before `barrier.arrive 1, 64` (round A), warp 2's store
#   after round B of the same barrier, the rounds joined by a relaxed flag. A q_* or part_* row above 0 is a load that
#   returned a store made after a later round of the barrier (q_*) or after its own round (part_*, PTX's own order):
#   D-BAR's grant broken on the H200 (q_*), or a hardware fault of the barrier itself (part_*). rq_* rows: a store before
#   round A read stale after round B (T1468's direction). A zero counts only where the row's cal_pre_* fired in the same file.
# - T1485 (mbar-phase/, row 2, D-OBJ): an mbarrier's phase-2t releasing arrive (after A's access) and a phase-2t+1 acquiring
#   wait, the later phase completed by a relaxed relay (B's flag-polled arrive, or the waiter's own arrive in s*_ rows).
#   A q_* or sq_* row above 0 (a load overtaken by, or a load stale against, the access across the phases) breaks the
#   cross-phase order the model grants: in one CTA for q_* and sq_*, across CTAs for sq_cl_* (the model judges q_cl_*
#   racy, so there it would only confirm PTX's text). A zero counts where the row's cal_pre_* or scal_pre_* fired.
# - T1486 (bar-peer/, row 3, D-BAR's lifetime corner): a cluster peer's remote store into (or load from) rank 0's shared
#   memory before round A, rank 0's access after a cluster release made after round B. An sq_* row above 0 is the remote
#   access landing after (or reading past) rank 0's later access, so the barrier's earlier round would not keep the peer
#   CTA's memory alive (S:1666-1669): the model's clean verdict on Tests/Ends.lean lifetime_phase_hidden would be wrong
#   on the H200. A zero counts where the same configuration's scal_pre_* (or scal_spin_*) fired. On the B300 the store
#   direction fired 94-100%, but the load direction's scal_pre_ld_* barely fired once the load stayed queued behind the
#   flood (scal_spin_ld_* about 0.1%), so a load-direction zero says little there. The literal-shape rows (q_*,
#   cal_post_*) are kept as on the B300, where only cal_post_* and part_cal_* fired.
# - T1488 (init-bulk/, the inventory's D-INIT): fa3-dq-postprocess's mbarrier.init then, at once, the same thread's
#   arrive.expect_tx and bulk copy (same_*), and tma-scale's init, fence.mbarrier_init and bar.sync before another
#   warp's (other_*). A same_* or other_* row with stale, timeout or lost above 0 is the init overtaken on the H200:
#   D-INIT's grant broken there, as compiled (ptxas holds the hand-off on the init for sm_90a too: audit.txt prints
#   `held` per kernel, and a `not held` line would make the row the machine's). The noinit_* calibrations read stale
#   or fault the launch (on the B300 every 256-launch process faulted, cudaErrorLaunchFailure); a zero counts where
#   its build's noinit rows went stale or faulted.
# - T1489 (read-cross/, the inventory's third item: the `.read` proxy crossing in c70's epilogue): warp 0's tensor stores
#   of a shared buffer, `cp.async.bulk.wait_group.read 1`, `bar.sync 1, 128`, then warps 1-3 overwrite the buffer with
#   no proxy fence; test-b.cu (runb-*.txt, rows prefixed p) the same with plain bulk stores. A q, c70, pq or pc70 line
#   with trials_fresh above 0 is the overwrite reaching the waited group's copy: the
#   model's reading of `.read` as a proxy fence carried by a barrier (Cross) broken on the H200. A zero counts where
#   the cal lines fired; samebin.txt gives the fresh trials a mere delay of q's wait length would predict (on the B300
#   68,727-81,273 per build; c70's wait finds its group done, so its zero is uncalibrated). audit.txt prints `ok` per
#   kernel when ptxas keeps `DEPBAR.LE SB0, 0x1` before warp 0's `BAR.SYNC`.
# - T1506 (bar-two-sites/): two warps of one CTA reach one aligned CTA barrier from two PTX lines
#   (diamond, far apart, call, guarded @p/@!p, bar.sync against barrier.cta.sync.aligned or barrier.sync, bar.sync against
#   bar.arrive, counted bar.sync 1, 64 beside other warps, bar.red.popc), 2 and 8 warps. A question row (not cal_ or hang_)
#   with done below its target, stale or newer above 0, popc_bad above 0, or a HANG or ERROR line is the two-line reading
#   (the model's: the same instruction within each warp) broken on the H200; litmus collectives/
#   aligned-bar-sync-two-warps-two-sites-undefined and cta-branched-aligned-bar-sync-two-sites then stay bad. A zero counts
#   where the same width's cal_nobar row went stale in the same file; audit.txt says per kernel whether ptxas kept the
#   two lines (`two`) or merged them (`MERGED`: that row then decides nothing). hang-<tool>.txt: lanes of one warp at the
#   two lines, expected to hang (the watchdog's HANG, exit 3) or fault; `SANITY OK` after each shows the GPU recovered.
#   Run last: it hangs the GPU for 10 s per row and build.
# - T1507 (cpasync-inc/): cp.async.mbarrier.arrive's increment (no .noinc) against other threads'
#   arrivals on the same mbarrier, same CTA and peer CTA, .cta/.cluster, release/relaxed. A q_* row with stuck, early,
#   drift, txdebt or pend_bad above 0 is a lost or doubled update on the H200: D-C1's grant broken for this instruction.
#   A zero counts where every cal_txlost and cal_skip row of the same file has hit equal to trials; the rows with an
#   arrival too many (cal_noinc, cal_dup) may fault their launch instead, as on the B300. audit.txt gives the lowering per kernel
#   (on the B300 a tx-count +1, SYNCS.ARRIVE.TRANS64.RED.A0T1; sm_90a may differ).
# - T1509 (bar-omitted/): one phase of a named barrier reached with the count omitted at one line and given at another
#   (`barrier.arrive 1, 64; barrier.sync 1;` by one warp, the litmus collectives/bar-arrive-then-omitted-sync-two-warps;
#   two warps' omitted sync against a given sync or arrive, either first). On the B300 every such row (q_*, m_*, ord_*,
#   cal_late, lit_mix) failed launch 0 with cudaErrorIllegalInstruction in every build, while cal_both* returned (ret =
#   done), cal_lone and cnt_n96 needed the rescue every round, and seq_w2 and seq4_w4 (the two forms in separate phases)
#   completed. On the H200: a q_*, m_* or ord_* row that completes says the H200 does not fault the mix (then ret = done
#   means warp 0 returned alone, the counting reading; resc = done that it waited for the held warp); a seq row that fails
#   says separate phases do not mix there. A row counts only where cal_both_w2 has ret = done and cal_lone_w2 resc = done
#   in the same file. lit-*.txt: lit_mix_w2's verdict on the litmus program itself (completes, ERROR or HANG), beside
#   lit_both_w2 (must complete) and hang_lone_w2 (must HANG); later literal rows stop after the first failure.
# Each record's README (hardware/b300-2026-12-*/T<n>/) gives the B300's numbers to compare.
set -u
OUT=${1:?OUT}; G=${2:?GPU}
D=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
export ARCH=90a CUDA_DEVICE_ORDER=PCI_BUS_ID
T=""; for v in 13.3 12.9 13.0 13.1 13.2; do [ -x /usr/local/cuda-$v/bin/nvcc ] && T="$T $v"; done
[ -z "$T" ] && { echo "no /usr/local/cuda-{12.9,13.0-13.3}/bin/nvcc"; exit 1; }
newest=$(for v in $T; do echo $v; done | sort -V | tail -1)
export JITNVCC=${JITNVCC:-/usr/local/cuda-$newest/bin/nvcc}
{ date; hostname; nvidia-smi -i $G --query-gpu=index,uuid,name,driver_version,memory.used,utilization.gpu --format=csv; echo "builds:$T jit ($JITNVCC)"; } > "$OUT/setup.txt"
# the peer-engine record's script takes the JIT's nvcc from /usr/local/cuda-13.3 only: without it, its JIT build is skipped
PT="$T"; [ -x /usr/local/cuda-13.3/bin/nvcc ] && PT="$PT jit"
export TOOLS="$T jit"
# builds first, before any run
TOOLS="$PT" "$D/peer-engine-cta-wait/run.sh" build "$OUT/t1476"
for r in bar-war:t1484 mbar-phase:t1485 bar-peer:t1486 init-bulk:t1488 read-cross:t1489 bar-two-sites:t1506 cpasync-inc:t1507 bar-omitted:t1509; do "$D/${r%:*}/run.sh" build "$OUT/${r#*:}"; done
# runs: T1476's and T1477's two plans each (their READMEs' H200 lines; each plan's run files renamed with its cluster
# size), then rows 1-3, T1488 and T1489 at the B300's launch counts
pe() { local k=$1 prog=$2; shift 2
  TOOLS="$PT" "$D/peer-engine-cta-wait/run.sh" run "$OUT/t1476" $G 20000 2000 $prog "$@"
  for f in "$OUT"/t1476/run-$prog-*.txt; do case $f in *-k2.txt|*-k16.txt) ;; *) mv "$f" "${f%.txt}-$k.txt" ;; esac; done; }
pe k2 test gstmrw darh lb
pe k16 test gstmrw dh lb 16,1024,4096,16384,65536 0,1,2 -512,-256,-128,-64,0,64,128,256,512,1024,2048,4096,8192,16384 16
pe k2 st-red sr darh la
pe k16 st-red sr dh la 1,32,1024 0,1,2 -512,-256,-128,-64,0,64,128,256,512,1024,2048,4096 16
"$D/bar-war/run.sh" run "$OUT/t1484" $G 256
"$D/mbar-phase/run.sh" run "$OUT/t1485" $G 256
"$D/bar-peer/run.sh" run "$OUT/t1486" $G 512
"$D/init-bulk/run.sh" run "$OUT/t1488" $G 256
"$D/read-cross/run.sh" run "$OUT/t1489" $G 256
"$D/bar-two-sites/run.sh" run "$OUT/t1506" $G 32
"$D/cpasync-inc/run.sh" run "$OUT/t1507" $G 16
"$D/bar-omitted/run.sh" run "$OUT/t1509" $G 16
# SASS audits (each record's README says what they print); the JIT's SASS is written by the run step
python3 "$D/bar-war/audit.py" "$OUT"/t1484/test-*.sass > "$OUT/t1484/audit.txt" 2>&1
for r in t1485 t1486; do python3 "$D/mbar-phase/audit.py" "$OUT/$r"/test-*.sass > "$OUT/$r/audit.txt" 2>&1; done
python3 "$D/init-bulk/audit.py" "$OUT"/t1488/test-*.sass > "$OUT/t1488/audit.txt" 2>&1
python3 "$D/read-cross/audit.py" "$OUT"/t1489/test-*.sass "$OUT"/t1489/testb-*.sass > "$OUT/t1489/audit.txt" 2>&1
python3 "$D/read-cross/samebin.py" "$OUT"/t1489/run-*.txt "$OUT"/t1489/runb-*.txt > "$OUT/t1489/samebin.txt" 2>&1
{ for f in "$OUT"/t14*/run-*.txt "$OUT"/t1489/runb-*.txt "$OUT"/t150[67]/run-*.txt "$OUT"/t1509/run-*.txt; do echo "== $f"; grep -E '^(row|exit|device)|trials_fresh=' "$f"; done; cat "$OUT/t1489/samebin.txt"; tail -1 "$OUT/t1506/audit.txt" "$OUT/t1507/audit.txt" "$OUT/t1509/audit.txt"; grep -E "^(jit|exit)" "$OUT/t1509/jit.txt"; } > "$OUT/summary.txt"
# last: T1506's hang calibrations (each hangs the GPU for 10 s, then a sanity run)
"$D/bar-two-sites/run.sh" hang "$OUT/t1506" $G
for f in "$OUT"/t1506/hang-*.txt; do echo "== $f"; grep -E '^(row|exit|sanity|SANITY|CUDA)' "$f"; done >> "$OUT/summary.txt"
# then T1509's literal rows (each may hang the GPU for 10 s; hang_lone must, once), each followed by a sanity run
"$D/bar-omitted/run.sh" lit "$OUT/t1509" $G
for f in "$OUT"/t1509/lit-*.txt; do echo "== $f"; grep -E '^(row|exit|sanity|SANITY|CUDA)' "$f"; done >> "$OUT/summary.txt"
date >> "$OUT/setup.txt"; echo "done: $OUT/summary.txt"
