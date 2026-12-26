import Tools.Runner

/-!
# The mbarrier support, decided

Programs on each side of each mbarrier rule, decided through the checker as `Defects.lean`'s are (`Runner.summary`:
`Runner.verdictOf`, the search on the thread step, each execution judged by the checker on events under the premises
`verdictOf` checks; a fault or an admitted outcome is found with its witness, a missing one means none found by a
bounded search).

* **Arrive counts** (S:29452–29455, S:29474–29475): `mbarrier.arrive`'s count operand is the arrive-on's count
  (`Upd.mb n tx`), its range Table 43's (S:28812–28846), one outside it refused by name (`Front/Decode.lean`). One
  arrive of count 2 completes a count-2 phase (`count_two_completes`: the query reads the phase complete), one of
  count 1 does not (`count_one_incomplete`: the outcome not found), one of count 2 on a count-1 phase is invalid
  (`count_above_pending`, T464: the launch faulted), a count of 0 is refused (`count_zero_refused`). A reading that
  ignores the count fails the first; one that completes the phase on any arrival fails the second; one that clamps
  the count to the pending arrivals fails the third.
* **`mbarrier.inval`** (S:29193–29209): a weak update defined on an mbarrier's state only, leaving leftover contents
  (`Upd.inval`); a read of what it left returns some number (`Exec.Returns`), and the phase window is one
  object's (`Exec.UnwaitedPhase`: no write that reads nothing, a re-`init`, between the query's source and the update in
  coherence). An inval of a word no `init` made an object is invalid and leaves leftover contents (`inval_uninit`), as
  does a second inval (`inval_twice`), and an inval does not count as an answer of `reads` (`inval_not_read_answer`); a
  load of an invalidated object's bytes reads leftover contents (`load_after_inval`); a store over
  them repurposes them, and a load reads it (`store_after_inval`, clean); `mbarrier.init` over a live object without an
  inval stays invalid (`reinit_live`, the litmus file `mbarrier/reinit-live-without-inval`). After an inval and a
  re-init, the old object's true query does not count for the new object's phase 1 (`reinit_window`, a window fault),
  and the new object's own query does (`reinit_queried`, clean). `Upd.obj` excludes `Upd.inval` (which ends the
  object, S:29197–29209), so D-C1 grants it no object-step atomicity (`inval_remote_cta_arrive_races`,
  `inval_same_cta_cp_async_weak_tx_races`; ordered by `.cluster` on both sides in `inval_remote_cluster_arrive_clean`,
  while object steps stay atomic in `wait_remote_cta_arrive_atomic_clean`, T745, HW0 cal., and in D-C1's open corner
  `cp_async_arrive_weak_tx_peer_certified`). A no-op inval fails `load_after_inval` and
  `store_after_inval`; an inval defined on any value fails `inval_uninit` and `inval_twice`; a window blind to the
  re-init fails `reinit_window`; one that a re-init anywhere before the update voids fails `reinit_queried`.
* **One history per word** (D-C1, `Exec.ScPerLoc` over `Exec.AtomicWith`): a peer CTA's default remote arrive and the
  home CTA's `.cta` queries are steps of one word, sequentially consistent with program order whatever their scopes.
  After a wait saw phase 0 complete, its thread's parity-1 query answers false (`remote_cta_wait_no_older_phase`); the
  arrive's `.cta` release still publishes nothing to the home CTA's wait (`remote_cta_publishes_nothing`, a race); and
  another warp, ordered after the waiter only by a relaxed flag, may still find phase 0 incomplete
  (`remote_cta_other_warp_lags`). The first holds of one-shot relaxed queries too
  (`remote_cta_one_shot_no_older_phase`). A reading by moral strength alone fails the first; one that moves the remote
  arrive's scope to the home CTA fails the second; one current phase that every later query reads fails the third; one
  that orders only a blocking or acquiring observation fails the fourth.
* **Phase-token waits** (S:29480–29484, S:29895–29904; D-FP, `Step.lean`'s `Phase.state`): an arrive returns a
  state whose bit 63 is the captured phase's parity, and a `try_wait`/`test_wait` on a state tests the phase of that
  parity. A `test_wait` on the token of an arrive in phase 1, after that arrive completed it, answers true
  (`token_own`: the outcome `out = 0` not found), and the litmus file `mbarrier/token-query-own-token` (T1404's
  pattern, allowed) admits its outcome (`token_query`). A reading that tests parity 0 for every token, or the token's
  low bit (the step's free choice of the other bits), admits `token_own`'s outcome.
* **Transactions below zero** (D-TXP, `Upd.mbStep`): a bulk copy's complete-tx is one update of the bytes copied (`.mb 0
  (-bytes)`, S:21281–21283), and the tx-count may run negative (S:28813–28846), so a delta taking a positive count below
  zero with no arrival pending is undefined, as the copy's pieces would end the phase there (`defined_iff_pieces_agree`,
  `copies_last_bad`). A copy's complete-tx of 256, the last arrival, then the `expect_tx` of 256 take the count below
  zero from zero and complete the phase cleanly (`copy_before_expect_clean`); an `arrive.expect_tx` of 128, the last
  arrival, then a 256-byte complete-tx takes the count below zero from above and is invalid (`expect_then_overcopy_bad`,
  T1318's shape), and with an `expect_tx` in its place the arrival is pending and the program is clean
  (`expect_then_overcopy_pending_clean`, T1770). A reading that forbids the count ever going negative, or negative with
  no arrival pending, fails the first; one applying the copy piecewise, so that a phase completes mid-copy, fails the
  second (that is what the B300 does, T1318: the model judges it bad instead); one that asks nothing of the arrivals
  fails the third.
-/

namespace Lachesis.Mbar

open Runner

def countTwoCompletes : String :=
  "name one arrive of count 2 completes phase 0 of a count-2 barrier\nstatus PTX S:29452-29455\nexpect allowed\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 2;\n  mbarrier.arrive.shared::cta.b64 _, [bar], 2;\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def countOneIncomplete : String :=
  "name one arrive of count 1 leaves phase 0 of a count-2 barrier incomplete\nstatus PTX S:29452-29455\nexpect forbidden\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 2;\n  mbarrier.arrive.shared::cta.b64 _, [bar], 1;\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def countAbovePending : String :=
  "name One arrive whose count exceeds the pending count (count 2 on a fresh count-1 barrier)\nrecords T464 (one 32-lane arrive on a count-16 barrier faulted the launch), T1022; hardware/index/mbarrier.md:7–8; ledger decided.md (Faults, never Safe: an arrive beyond the pending count)\nstatus HW+ · B H A (the launch faulted)\nnote Simplification: the record's 32 lanes of one arrive instruction on a count-16 barrier are one thread's arrive with count operand 2 on a count-1 barrier (both exceed the pending count in one update).\nexpect bad\nlocal .shared .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar], 2;\n"

def countZero : String :=
  "name an arrive of count 0 is refused (the count is in [1, 2^20 - 1])\nstatus PTX S:29474-29475, S:28812-28846\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar], 0;\n"

def invalUninit : String :=
  "name mbarrier.inval of a word no init made an object\nstatus PTX S:29208-29209\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.inval.shared::cta.b64 [bar];\n"

def invalTwice : String :=
  "name mbarrier.inval twice: the second inval is on no valid object\nstatus PTX S:29208-29209\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.inval.shared::cta.b64 [bar];\n  mbarrier.inval.shared::cta.b64 [bar];\n"

def loadAfterInval : String :=
  "name a load of an invalidated mbarrier's bytes reads leftover contents, some number\nstatus PTX S:29201-29206\nexpect unseen\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.inval.shared::cta.b64 [bar];\n  ld.shared.u64 %rd1, [bar];\n"

def storeAfterInval : String :=
  "name a store over an invalidated mbarrier repurposes its bytes, and a load reads it\nstatus PTX S:29203-29206\nexpect allowed\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.inval.shared::cta.b64 [bar];\n  st.shared.u64 [bar], 5;\n  ld.shared.u64 %rd1, [bar];\n  cvt.u32.u64 %r1, %rd1;\n  st.global.u32 [out], %r1;\nfinal out = 5\n"

def reinitLive : String :=
  "name Re-initializing a live barrier without inval (after its observed phase)\nrecords T845; hardware/index/mbarrier-lifetime.md:7\nstatus HW+ · B H (a fresh object, but the reused word lost to the old state in 32–55%)\nnote PTX: mbarrier.init on an initialized object is undefined (S:28749–28750), so the program is bad.\nnote A PTX precondition witness: the record's live object first tracked a 512-byte transfer and its word was reused and read back after the re-init; here the first phase is one plain arrive and nothing is read back.\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n"

def reinitWindow : String :=
  "name after inval and re-init, an arrive in the new object's phase 1 with no true query of its phase 0: the old object's true query of its phase 0 does not count\nstatus PTX S:28895-28897 (each primary phase of the object), S:29201-29209\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  mbarrier.inval.shared::cta.b64 [bar];\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n"

def reinitQueried : String :=
  "name after inval and re-init, a true query of the new object's phase 0 before the arrive in its phase 1 counts (the re-init lies before the query's source)\nstatus PTX S:28895-28897, S:29201-29209\nexpect allowed\nprogram clean\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.inval.shared::cta.b64 [bar];\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n"

def tokenOwn : String :=
  "name a test_wait on the token of an arrive in phase 1 reads the phase complete after that arrive completes it (the token's bit 63 names parity 1)\nstatus PTX S:29480-29484, S:29895-29898; D-FP\nexpect forbidden\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  mbarrier.arrive.shared::cta.b64 %rd2, [bar];\n  mbarrier.test_wait.shared::cta.b64 %p2, [bar], %rd2;\n  selp.u32 %r1, 1, 0, %p2;\n  st.global.u32 [out], %r1;\nfinal out = 0\n"

def tokenQuery : String :=
  "name A thread's own arrive token from phase 0 of a count-1 barrier, queried at once after that arrive completed phase 0, answers true\nrecords T166, T222, T233, T260; hardware/index/mbarrier.md:10; ledger decided.md (mbarrier objects: tokens answer by bit-63 parity, RS-a-12)\nstatus HW+ · B H (A computes it)\nnote The front end refuses a wait on a state token (D113), so this test is refused; kept for the record. Ages and cross-barrier tokens (no object tag) are not written, so this file does not separate the record's bit-63 parity decoding from a token that keeps its object and exact phase: both answer true here.\nexpect allowed\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  mbarrier.test_wait.shared::cta.b64 %p1, [bar], %rd1;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def tokenFieldUnnamedRace : String :=
  "name arrive token bits 43-62 unnamed guard racing store\nrecords T1404 T1417; PTX S:29482-29483, S:7116-7119\nstatus HW+\nexpect bad\ngrid 2\ndecl .global .u32 x;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  shr.u64 %rd2, %rd1, 43;\n  add.u64 %rd3, %rd2, 1;\n  setp.eq.u64 %p1, %rd3, 0x100000;\n  @%p1 st.global.u32 [x], 1;\nthread 1 0\n  ld.global.u32 %r1, [x];\n"

def tokenWordUnnamedRace : String :=
  "name arrive token high word unnamed guard racing store\nrecords T1404 T1417; PTX S:29482-29483, S:7116-7119\nstatus HW+\nexpect bad\ngrid 2\ndecl .global .u32 x;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  setp.gt.u64 %p1, %rd1, 0x7000000000000000;\n  @%p1 st.global.u32 [x], 1;\nthread 1 0\n  ld.global.u32 %r1, [x];\n"

def txDeltaAboveRangeInRangeResult : String :=
  "name expect_tx operand 2*(2^20 - 1) - 1 from debt -(2^20 - 1) is invalid (T1144 row Q8, D-TXP)\nrecords T1144; PTX S:28840-28844, S:29289\nstatus HW+ · B H\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 1048575;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 2097149;\n"

def txCompleteAboveRangeInRangeResult : String :=
  "name complete_tx operand 2*(2^20 - 1) - 1 from +(2^20 - 1) is invalid (T1144 row Q9, D-TXP)\nrecords T1144; PTX S:28840-28844, S:29372\nstatus HW+ · B H\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 1048575;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 2097149;\n"

def txDeltaMaxInRangeClean : String :=
  "name complete_tx 2^20 - 1 balanced by expect_tx 2^20 - 1 completes cleanly\nrecords T1144; PTX S:28840-28844, S:29289\nstatus PTX\nexpect allowed\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 1048575;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 1048575;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p0, [bar], 0;\n  @!%p0 bra LW;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def copyBeforeExpectClean : String :=
  "name a copy's complete-tx of 256 before its expect_tx of 256 takes the count below zero from zero, which D-TXP allows, and the last arrival finds it there: clean\nstatus PTX S:21281-21283, S:28813-28846, S:28996-29002; D-TXP\nexpect allowed\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 256;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 256;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p0, [bar], 0;\n  @!%p0 bra LW;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def expectThenOvercopyBad : String :=
  "name T1318's shape: arrive.expect_tx 128, the last arrival, then a 256-byte copy's complete-tx takes the positive count below zero from above, undefined under D-TXP (the B300 instead completes phase 0 mid-copy, T1318): bad\nrecords T1318; PTX S:21281-21283, S:28996-29002; D-TXP\nstatus D-TXP (the model judges it invalid; the litmus file t1318-piecewise-complete-tx-midcopy-phase0-allowed stays allowed on the B300)\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 _, [bar], 128;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 256;\n"

def expectThenOvercopyPendingClean : String :=
  "name expect_tx 128 then a 256-byte copy's complete-tx takes the positive count below zero from above with the one arrival pending, which holds the phase open: clean\nrecords T1770; PTX S:28813-28846, S:28996-29002; D-TXP\nstatus HW0 cal.; PTX\nexpect allowed\nprogram clean\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 128;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 256;\n"

def invalRemoteCtaArriveRaces : String :=
  "name mbarrier.inval after remote .relaxed.cta arrive and .acquire.cta wait races (D-C1 excludes .inval)\nrecords PTX S:7116-7119 S:29197-29209 S:29496-29499\nstatus PTX\nexpect bad\ngrid 2\ncluster 2\ndecl .global .u32 ready;\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  st.release.cluster.global.u32 [ready], 1;\n  L0:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra L0;\n  mbarrier.inval.shared::cta.b64 [mb];\nthread 1 0\n  L1:\n  ld.acquire.cluster.global.u32 %r8, [ready];\n  setp.ne.u32 %p8, %r8, 1;\n  @%p8 bra L1;\n  mov.u32 %r0, mb;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%r1];\n"

def invalRemoteClusterArriveClean : String :=
  "name mbarrier.inval after remote .relaxed.cluster arrive and .acquire.cluster wait is ordered\nrecords PTX S:7247-7257 S:29197-29209 S:29496-29499\nstatus PTX\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .global .u32 ready;\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  st.release.cluster.global.u32 [ready], 1;\n  L0:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra L0;\n  mbarrier.inval.shared::cta.b64 [mb];\nthread 1 0\n  L1:\n  ld.acquire.cluster.global.u32 %r8, [ready];\n  setp.ne.u32 %p8, %r8, 1;\n  @%p8 bra L1;\n  mov.u32 %r0, mb;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%r1];\n"

def waitRemoteCtaArriveAtomicClean : String :=
  "name non-inval mbarrier steps stay atomic with remote .relaxed.cta arrive under D-C1\nrecords T745; PTX S:29496-29499\nstatus HW0 cal. · B H\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .global .u32 ready;\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  st.release.cluster.global.u32 [ready], 1;\n  L0:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra L0;\nthread 1 0\n  L1:\n  ld.acquire.cluster.global.u32 %r8, [ready];\n  setp.ne.u32 %p8, %r8, 1;\n  @%p8 bra L1;\n  mov.u32 %r0, mb;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%r1];\n"

def invalSameCtaCpAsyncWeakTxRaces : String :=
  "name Warp 1's cp.async.mbarrier.arrive increments the barrier word weakly and arrives .relaxed.cta; warp 0 waits .acquire.cta for phase 0 and invalidates the barrier: the weak increment and the invalidation race\nrecords PTX S:7116-7119 S:29197-29209 S:29493-29494 S:29758-29760\nstatus PTX\nexpect bad\nblock 64\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  bar.sync 0;\n  L0:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra L0;\n  mbarrier.inval.shared::cta.b64 [mb];\nthread 0 32\n  bar.sync 0;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [mb];\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [mb];\n"

def cpAsyncArriveWeakTxPeer : String :=
  "name CTA 0's cp.async.mbarrier.arrive increments the barrier word weakly while CTA 1 arrives .relaxed.cta through mapa: PTX calls the two conflicting writes racy, and D-C1 certifies them clean\nrecords PTX S:7101-7103 S:7116-7119 S:29496-29499 S:29758-29760\nstatus PTX\nexpect bad\ngrid 2\ncluster 2\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 2;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [mb];\n  mbarrier.arrive.shared::cta.b64 _, [mb];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u32 %r0, mb;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%r1];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def invalNotReadAnswer : String :=
  "name mbarrier.inval does not count as an answer of reads\nstatus PTX S:29197-29209\nexpect allowed\nprogram clean\ndecl .global .u32 x = 5;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.inval.shared::cta.b64 [bar];\n  ld.global.u32 %r1, [x];\nreads 0 5\n"
def remoteCtaNextParity : String :=
  "name After its parity-0 wait loop saw phase 0 complete (a local arrive and a peer CTA's default remote arrive), the thread's one-shot parity-1 query answers true: an older phase (D-C1)\nexpect forbidden\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 2;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cta.b64 _, [F];\n  LP:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra LP;\n  mbarrier.test_wait.parity.shared::cta.b64 %p2, [F], 1;\n  selp.u32 %r1, 1, 2, %p2;\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nthread 1 0\n  mov.u32 %r1, F;\n  mapa.shared::cluster.u32 %r2, %r1, 0;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cluster.b64 _, [%r2];\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nfinal out = 1\n"

def remoteCtaPublishesNothing : String :=
  "name A peer CTA's weak DSMEM store, then its default remote arrive on the home CTA's count-1 barrier; the home CTA's default wait loop, then a load of the stored word: the arrive's .cta release does not reach the wait across CTAs, so the store and the load race\nexpect bad\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 F;\nlocal .shared .align 4 .b32 x;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 1;\n  st.shared.u32 [x], 0;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [x];\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nthread 1 0\n  mov.u32 %r1, F;\n  mapa.shared::cluster.u32 %r2, %r1, 0;\n  mov.u32 %r3, x;\n  mapa.shared::cluster.u32 %r4, %r3, 0;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  st.shared::cluster.u32 [%r4], 1;\n  mbarrier.arrive.shared::cluster.b64 _, [%r2];\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nfinal out = 0\n"

def remoteCtaOtherWarpLags : String :=
  "name After a warp's wait saw phase 0 complete (its own arrive and a peer CTA's default remote arrive), another warp of the CTA that read the first warp's later relaxed flag queries phase 0 and finds it incomplete\nexpect unseen\ngrid 2\ncluster 2\nblock 64\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 F;\nlocal .shared .align 4 .b32 flag;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 2;\n  st.shared.u32 [flag], 0;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cta.b64 _, [F];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra LW;\n  st.relaxed.cta.shared.u32 [flag], 1;\nthread 0 32\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  LF:\n  ld.relaxed.cta.shared.u32 %r1, [flag];\n  setp.ne.u32 %p2, %r1, 1;\n  @%p2 bra LF;\n  mbarrier.test_wait.parity.shared::cta.b64 %p3, [F], 0;\n  selp.u32 %r2, 1, 2, %p3;\n  st.global.u32 [out], %r2;\nthread 1 0\n  mov.u32 %r1, F;\n  mapa.shared::cluster.u32 %r2, %r1, 0;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cluster.b64 _, [%r2];\nfinal out = 2\n"

def remoteCtaOneShotNextParity : String :=
  "name After its one-shot relaxed parity-0 query found phase 0 complete (a local arrive and a peer CTA's default remote arrive), the thread's next one-shot relaxed parity-1 query answers true: an older phase (D-C1)\nexpect forbidden\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 2;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cta.b64 _, [F];\n  mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 %p1, [F], 0;\n  mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 %p2, [F], 1;\n  selp.u32 %r1, 1, 0, %p1;\n  selp.u32 %r2, 2, 0, %p2;\n  add.u32 %r3, %r1, %r2;\n  st.global.u32 [out], %r3;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nthread 1 0\n  mov.u32 %r1, F;\n  mapa.shared::cluster.u32 %r2, %r1, 0;\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n  mbarrier.arrive.shared::cluster.b64 _, [%r2];\n  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\nfinal out = 3\n"

theorem count_two_completes : summary countTwoCompletes = some ([], true) := by native_decide

theorem count_one_incomplete : summary countOneIncomplete = some ([], false) := by native_decide

theorem count_above_pending : summary countAbovePending = some (["invalid"], true) := by native_decide

theorem count_zero_refused :
    (match verdictOf countZero with
      | .error e => e.startsWith "refused: an mbarrier count outside"
      | .ok _ => false) = true := by native_decide

theorem inval_uninit : (verdictOf invalUninit).toOption.map (·.1.faults) = some ["invalid"] := by native_decide

theorem inval_twice : (verdictOf invalTwice).toOption.map (·.1.faults) = some ["invalid"] := by native_decide

theorem load_after_inval : summary loadAfterInval = some ([], true) := by native_decide

theorem store_after_inval : summary storeAfterInval = some ([], true) := by native_decide

theorem reinit_live : summary reinitLive = some (["invalid"], true) := by native_decide

theorem reinit_window : summary reinitWindow = some (["window"], true) := by native_decide

theorem reinit_queried : summary reinitQueried = some ([], true) := by native_decide

/-- `Runner.summary` where a run reads an `mbarrier.arrive`'s open state (`Found.opened`). -/
def openSummary (text : String) : Option (List String × Bool) :=
  match verdictOf text with
  | .ok (v, some "an open value tried over the written values only") => some (v.faults, v.admits)
  | _ => none

theorem token_own : openSummary tokenOwn = some ([], false) := by native_decide

theorem token_query : openSummary tokenQuery = some ([], true) := by native_decide

theorem token_field_unnamed_race : openSummary tokenFieldUnnamedRace = some (["race"], true) := by native_decide

theorem token_word_unnamed_race : openSummary tokenWordUnnamedRace = some (["race"], true) := by native_decide

theorem tx_delta_above_range_invalid : summary txDeltaAboveRangeInRangeResult = some (["invalid"], true) := by native_decide

theorem tx_complete_above_range_invalid :
    summary txCompleteAboveRangeInRangeResult = some (["invalid"], true) := by native_decide

theorem tx_delta_max_in_range_clean : summary txDeltaMaxInRangeClean = some ([], true) := by native_decide

theorem copy_before_expect_clean : summary copyBeforeExpectClean = some ([], true) := by native_decide

theorem expect_then_overcopy_bad : summary expectThenOvercopyBad = some (["invalid"], true) := by native_decide

theorem expect_then_overcopy_pending_clean :
    summary expectThenOvercopyPendingClean = some ([], true) := by native_decide

theorem inval_remote_cta_arrive_races : summary invalRemoteCtaArriveRaces = some (["race"], true) := by native_decide

theorem inval_remote_cluster_arrive_clean : summary invalRemoteClusterArriveClean = some ([], true) := by native_decide

theorem wait_remote_cta_arrive_atomic_clean : summary waitRemoteCtaArriveAtomicClean = some ([], true) := by native_decide

theorem inval_same_cta_cp_async_weak_tx_races :
    summary invalSameCtaCpAsyncWeakTxRaces = some (["race"], true) := by native_decide

/-- D-C1 (`Exec.AtomicWith`, `Upd.obj`): `cp.async.mbarrier.arrive`'s weak increment (`Upd.mbInc`) and another
thread's `.relaxed.cta` arrive are not morally strong (S:7101–7103), so PTX calls them racy (S:7116–7119), while D-C1
makes both object steps atomic and the program clean, as the B300 has them (T1507: none lost). -/
theorem cp_async_arrive_weak_tx_peer_certified :
    summary cpAsyncArriveWeakTxPeer = some ([], true) := by native_decide

theorem inval_not_read_answer : summary invalNotReadAnswer = some ([], true) := by native_decide

/-- D-C1 (`Exec.ScPerLoc` over `Exec.AtomicWith`): a peer CTA's default remote arrive is not morally strong with the
home CTA's `.acquire.cta` queries (S:7101–7103), yet the word's steps are sequentially consistent per location, so a
thread whose wait saw phase 0 complete never answers a later query from phase 0: its parity-1 query is false
(S:29911–29914; T748, T758, T1650). A reading that orders only morally strong steps admits the outcome. -/
theorem remote_cta_wait_no_older_phase : summary remoteCtaNextParity = some ([], false) := by native_decide

/-- The scopes still bound synchronization (`Exec.Obs`, `Exec.Sync`): the peer's `.release.cta` arrive does not
publish its DSMEM store to the home CTA's `.acquire.cta` wait (S:29496–29497, S:29949–29950), so the store and the
later load race. A reading that makes the remote arrive morally strong with the home CTA's waits finds it clean. -/
theorem remote_cta_publishes_nothing : summary remoteCtaPublishesNothing = some (["race"], true) := by native_decide

/-- Sequential consistency per location orders one thread's view, not every observer's: another warp that read the
waiter's later relaxed flag may still find phase 0 incomplete (the B300 never showed it, T1579's relaxed control). A
reading of one current phase that every later query reads forbids it. -/
theorem remote_cta_other_warp_lags : summary remoteCtaOtherWarpLags = some ([], true) := by native_decide

/-- The order is the word's, not an acquiring wait's: with both queries one-shot and relaxed, so that neither acquires
nor heads an acquire pattern (D-Q1), a thread whose parity-0 query found phase 0 complete still never answers its next
parity-1 query from phase 0 (qy11, T748). A reading that orders only a blocking or acquiring observation admits it. -/
theorem remote_cta_one_shot_no_older_phase : summary remoteCtaOneShotNextParity = some ([], false) := by native_decide

#print axioms count_two_completes
#print axioms count_one_incomplete
#print axioms count_above_pending
#print axioms count_zero_refused
#print axioms inval_uninit
#print axioms inval_twice
#print axioms load_after_inval
#print axioms store_after_inval
#print axioms reinit_live
#print axioms reinit_window
#print axioms reinit_queried
#print axioms token_own
#print axioms token_query
#print axioms token_field_unnamed_race
#print axioms token_word_unnamed_race
#print axioms tx_delta_above_range_invalid
#print axioms tx_complete_above_range_invalid
#print axioms tx_delta_max_in_range_clean
#print axioms copy_before_expect_clean
#print axioms expect_then_overcopy_bad
#print axioms inval_remote_cta_arrive_races
#print axioms inval_remote_cluster_arrive_clean
#print axioms wait_remote_cta_arrive_atomic_clean
#print axioms inval_same_cta_cp_async_weak_tx_races
#print axioms cp_async_arrive_weak_tx_peer_certified
#print axioms inval_not_read_answer
#print axioms remote_cta_wait_no_older_phase
#print axioms remote_cta_publishes_nothing
#print axioms remote_cta_other_warp_lags
#print axioms remote_cta_one_shot_no_older_phase

/-! ## What D-TXP asks (T1318, T1770) -/

private theorem mbStep_iff {a : Nat} {t : Int} {s : MbState} {v : Val} : Upd.mbStep a t (.mbar s) = some v ↔
    (a ≤ s.pending ∧ t.natAbs < 2 ^ 20 ∧ (s.tx + t).natAbs < 2 ^ 20 ∧ (s.tx ≤ 0 ∨ 0 ≤ s.tx + t ∨ a < s.pending)) ∧
      .mbar (s.step a t) = v := by
  simp [Upd.mbStep, MbState.txOk]

/-- **D-TXP asks exactly that a copy may land in pieces.** Within the counts' ranges, a complete-tx of `b` bytes is
defined on a state just where any two pieces of it, stepped one after the other (`MbState.step`), leave the state the
whole leaves. The rule without its last disjunct fails this: a state with an arrival pending. -/
theorem defined_iff_pieces_agree {s : MbState} {b : Nat} (hb : MbState.txOk (-b)) (hsb : MbState.txOk (s.tx - b)) :
    (Upd.mbStep 0 (-b) (.mbar s)).isSome ↔ ∀ b₁ b₂ : Nat, 0 < b₁ → 0 < b₂ → b₁ + b₂ = b →
      (s.step 0 (-b₁)).step 0 (-b₂) = s.step 0 (-b) := by
  simp only [MbState.txOk, decide_eq_true_eq] at hb hsb
  constructor
  · rintro h b₁ b₂ h₁ h₂ rfl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨⟨-, -, -, hd⟩, -⟩ := mbStep_iff.1 hv
    have e : s.step 0 (-b₁) = ⟨s.count, s.phase, s.pending, s.tx + -b₁⟩ := by
      simp only [MbState.step, Bool.and_eq_true, beq_iff_eq, Nat.sub_zero]
      exact ite_eq_right (by omega)
    rw [e]
    simp only [MbState.step, show s.tx + -(b₁ : Int) + -b₂ = s.tx + -((b₁ + b₂ : Nat) : Int) by omega]
  · intro h
    by_contra hn
    have hu : ¬(s.tx ≤ 0 ∨ 0 ≤ s.tx + -(b : Int) ∨ 0 < s.pending) := fun hd =>
      hn (Option.isSome_iff_exists.2 ⟨_, mbStep_iff.2 ⟨by omega, rfl⟩⟩)
    have h := congrArg MbState.phase (h s.tx.toNat (b - s.tx.toNat) (by omega) (by omega) (by omega))
    have e : s.step 0 (-(s.tx.toNat : Int)) = ⟨s.count, s.phase + 1, s.count, 0⟩ := by
      simp only [MbState.step, Bool.and_eq_true, beq_iff_eq, Nat.sub_zero]
      exact ite_eq_left (by omega)
    have e' : s.step 0 (-(b : Int)) = ⟨s.count, s.phase, s.pending, s.tx + -b⟩ := by
      simp only [MbState.step, Bool.and_eq_true, beq_iff_eq, Nat.sub_zero]
      exact ite_eq_right (by omega)
    rw [e, e'] at h
    simp only [MbState.step] at h
    split at h <;> dsimp only at h <;> omega

/-- Every update of `L`, applied in turn from `s`, is defined and reads phase `p`. -/
private def Within (p : Nat) (s : MbState) (L : List (Nat × Int)) : Prop :=
  ∀ l u r, L = l ++ u :: r → ∃ t, l.foldlM (fun v u => Upd.mbStep u.1 u.2 v) (.mbar s) = some (.mbar t) ∧
    t.phase = p ∧ (Upd.mbStep u.1 u.2 (.mbar t)).isSome

private theorem Within.cons {p : Nat} {s : MbState} {u : Nat × Int} {L : List (Nat × Int)} (h : Within p s (u :: L)) :
    s.phase = p ∧ u.1 ≤ s.pending ∧ (s.tx ≤ 0 ∨ 0 ≤ s.tx + u.2 ∨ u.1 < s.pending) ∧ Within p (s.step u.1 u.2) L := by
  obtain ⟨t, ht, hp, hd⟩ := h [] u L rfl
  obtain rfl : s = t := by simpa using ht
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd
  obtain ⟨hc, rfl⟩ := mbStep_iff.1 hv
  refine ⟨hp, hc.1, hc.2.2.2, fun l v r e => ?_⟩
  obtain ⟨t, ht, h'⟩ := h (u :: l) v r (by rw [e]; rfl)
  exact ⟨t, by rwa [List.foldlM_cons, hv] at ht, h'⟩

/-- **Where a phase can end mid-copy, an order of whole updates is bad.** `U` are a phase's updates when it ends early,
as (arrivals, transactions): every arrival has come, and the count left is of the bytes that landed so far, more than
none and fewer than the pending copies `B` bring. Then with the copies last, each landing whole, not every update is
defined on a state of the phase: one is undefined (D-TXP), or one reads the next phase, which nothing saw begin
(`Exec.UnwaitedPhase`). -/
theorem copies_last_bad {c : Nat} {U : List (Nat × Int)} {B : List Nat} (ha : (U.map (·.1)).sum = c)
    (h0 : 0 < (U.map (·.2)).sum) (hB : (U.map (·.2)).sum < B.sum) :
    ¬∀ l u r, U ++ B.map (fun b : Nat => (0, -(b : Int))) = l ++ u :: r →
      ∃ s, l.foldlM (fun v u => Upd.mbStep u.1 u.2 v) (.mbar (.fresh c)) = some (.mbar s) ∧ s.phase = 0 ∧
        (Upd.mbStep u.1 u.2 (.mbar s)).isSome := by
  suffices H : ∀ s : MbState, (U.map (·.1)).sum = s.pending → 0 < s.tx + (U.map (·.2)).sum →
      s.tx + (U.map (·.2)).sum < B.sum → ¬Within 0 s (U ++ B.map fun b : Nat => (0, -(b : Int))) from
    H (.fresh c) ha (by simpa [MbState.fresh] using h0) (by simpa [MbState.fresh] using hB)
  clear ha h0 hB
  induction U with
  | nil =>
    induction B with
    | nil => intro s _ h0 hB; simp at h0 hB; omega
    | cons b B ih =>
      intro s ha h0 hB h
      obtain ⟨hp, -, hx, h⟩ := h.cons
      simp only [List.map_nil, List.sum_nil, List.sum_cons, add_zero] at ha h0 hB hx
      by_cases hz : s.tx = b
      · cases B with
        | nil => simp at hB; omega
        | cons b' B =>
          have := h.cons.1
          simp [MbState.step, ← ha, hz, hp] at this
      · have e : s.step 0 (-b) = ⟨s.count, s.phase, s.pending, s.tx - b⟩ := by
          simp only [MbState.step, Nat.sub_zero, Bool.and_eq_true, beq_iff_eq]
          rw [ite_eq_right (by omega)]; rfl
        rw [e] at h
        refine ih _ ?_ ?_ ?_ h <;> simp only [List.map_nil, List.sum_nil, add_zero] <;> omega
  | cons u U ih =>
    intro s ha h0 hB h
    obtain ⟨hp, hu, -, h⟩ := h.cons
    simp only [List.map_cons, List.sum_cons] at ha h0 hB
    by_cases hz : s.pending - u.1 = 0 ∧ s.tx + u.2 = 0
    · have e : (s.step u.1 u.2).phase = 1 := by simp [MbState.step, hz, hp]
      cases hL : U ++ B.map fun b : Nat => (0, -(b : Int)) with
      | nil =>
        simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hL
        simp [hL] at h0 hB; omega
      | cons v L =>
        have h : Within 0 (s.step u.1 u.2) (U ++ _) := h
        rw [hL] at h
        have := h.cons.1
        omega
    · have e : s.step u.1 u.2 = ⟨s.count, s.phase, s.pending - u.1, s.tx + u.2⟩ := by
        simp only [MbState.step, Bool.and_eq_true, beq_iff_eq]
        rw [ite_eq_right hz]
      rw [e] at h
      exact ih _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) h

end Lachesis.Mbar
