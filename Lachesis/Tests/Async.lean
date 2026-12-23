import Tools.Runner

/-!
# The asynchronous copies and transaction counts, decided

Programs on each side of each rule a check adds, decided through the checker as `Mbar.lean`'s are (`Runner.summary`:
the search on the thread step, each execution judged by the checker on events; a fault or an admitted outcome is found
with its witness, a missing one means none found by a bounded search).

* **The bulk async-group** (`Instr.cpBulk … none`, `Instr.groupCommit`, `Instr.asyncWait`; S:21287–21288, S:23033–23099): a
  bulk copy from shared memory to global completes at its group's wait, so the issuer's later load reads it
  (`group_wait_sees_copy`), and without the wait the load races with the copy (`group_no_wait_races`). `wait_group 1`
  completes the older of two groups (`wait_one_first_group`) and not the newer (`wait_one_second_races`).
  `wait_group.read` completes the copy's read, so a later store to the source is clean behind a `fence.proxy.async`
  (`read_wait_source_reuse`), and races without one (`read_wait_source_unfenced_races`), as the implicit proxy fence
  follows the copy's completion (S:20841–20843), and not its write (`read_wait_dest_races`). A reading that completes nothing fails the first and third; one that completes
  every group fails `wait_one_second_races`; one that takes `.read` for the full wait fails `read_wait_dest_races`, one
  that ignores it fails `read_wait_source_reuse`, one that crosses proxies at it fails
  `read_wait_source_unfenced_races`. A copy's size is its operand's value when it executes: a register
  holding 16 copies the 16 bytes (`register_size`), one holding 8 is undefined (`register_size_eight`, S:21219–21220);
  a reading that ignores a register size, or checks only an immediate one, fails one of them.
* **Bulk copy directions** (`Instr.cpBulk`; S:21244–21285): a copy from `.shared::cta` into the executing CTA's own
  memory is undefined (`own_rank_copy`, S:21241–21242, T158: the launch faulted); a reading that drops the different-CTA
  rule makes it clean. A copy from global into a peer CTA's shared memory by a `mapa`'d register writes the peer's
  memory: the peer's unordered load races with it, and the copy is still in flight when the peer exits
  (`peer_copy_races`); a reading that locates the destination or the mbarrier in the executing CTA's window loses the
  race. The same copy, and one from the issuer's shared memory, completing on the peer's mbarrier, lands, and the peer's
  acquiring wait reads it in a clean program: those two programs (`probe/p1b-peer-copy-register.litmus`,
  `probe/p2b-peer-copy-shared-cta.litmus`) are decided by the compiled checker (`evtchk`: PASS, `clean, outcome
  admitted`, in 36 s and 280 s), too slow for `native_decide`'s interpreter, and so are not stated here.
* **Non-bulk `cp.async`** (`Instr.cpAsync`, `Front.asyncWaitAll`, `Instr.cpArrive`; S:20856–21041, S:29751–29769): the copy
  completes at `wait_all` (`cp_async_wait_all`), at `commit_group` then `wait_group 0` (`cp_async_commit_wait`), and at
  a true wait on the mbarrier `cp.async.mbarrier.arrive.noinc` arrives on (`cp_async_arrive_noinc`); `wait_group 0`
  without a commit waits for no group, so the uncommitted copy races (`cp_async_uncommitted`). A reading of `wait_all`
  as `wait_group 0` alone fails `cp_async_wait_all`; one of `wait_group` that reports uncommitted copies fails
  `cp_async_uncommitted`; one that counts bulk commits among the `cp.async`-groups fails `wait_group_kinds`. The arrive-on
  tracks every prior `cp.async`, a committed one included (`cp_arrive_covers_committed`), and is ordered after no other
  earlier instruction of the thread (`cp_arrive_not_after_store`, S:7236–7240): a reading that tracks only uncommitted
  copies fails the first, one that orders the arrive-on after the thread's earlier store fails the second. Without
  `.noinc` the instruction counts one transaction (D-CPTX at `Instr.cpArrive`): the thread's weak expect of 1 and, in
  place of the arrive-on, a complete-tx of 1 once the copies complete. A count-1 phase completes only at both the
  thread's `mbarrier.arrive` and the complete-tx, so the true wait sees the copy (`cp_async_arrive_inc`: the thread's
  transaction precedes its arrive in program order, so in causality order, `CausalPo`, and in coherence, `CohCause`; a
  reading without that order lets the arrive complete the phase before either update lands), and the form
  alone leaves the phase open, a hang whose wait never returns (`cp_async_arrive_inc_alone`); a reading of the form as
  `.noinc` fails both. The thread's transaction past the tx-count's limit, 2^20 − 1, is undefined
  (`cp_async_arrive_inc_limit`), one at it not (`cp_async_arrive_inc_below_limit`); the increment on a phase with
  2^20 − 1 arrivals pending is undefined, as PTX's count passes its limit (`cp_async_arrive_inc_count_limit`,
  `Upd.mbInc`), one with 2^20 − 2 not (`cp_async_arrive_inc_count_below_limit`): a reading that leaves the pending count
  unbounded fails the first, one that bounds it one too low the second. The form orders nothing: the thread's earlier store still races with the waiter's load once a relaxed arrive
  completes the phase with the complete-tx (`cp_arrive_inc_not_after_store`); a reading of the transaction as a release
  fails it. Where a `complete_tx` left the tx-count at −1, the thread's transaction and arrive may complete a count-1
  phase before its copy, a phase PTX's pending count holds open (`cp_arrive_inc_negative_tx`: bad here, clean by PTX's
  counts; D-CPTX). The complete-tx may land before the thread's transaction: it completes a phase an `expect_tx` of 1
  holds open (`cp_arrive_inc_expect_tx_open`: bad here, clean by PTX's counts), and landing before the thread's earlier
  arrive it holds the phase open until the transaction lands, so a one-shot query between may answer false
  (`cp_arrive_inc_signal_first`; D-CPTX).
* **Transaction counts** (`Instr.mbTx`, `Instr.arrive`'s operands; S:28944–28956,
  S:29262–29430, S:29452–29475): an expect-tx keeps a count-1 phase from completing at its arrive
  (`expect_tx_holds`), the thread's complete-tx then completes it (`complete_tx_completes`), and a complete-tx driving the
  tx-count out of its range is invalid (`complete_tx_range`). An arrive's count in a register is its value
  (`arrive_reg_count`: 2 completes a count-2 phase), 0 is undefined (`arrive_reg_count_zero`), and a register
  transaction count is an expect-tx of its value (`arrive_expect_tx_reg`). A no-op expect-tx fails `expect_tx_holds`; a
  no-op complete-tx fails `complete_tx_completes`; a register count read as 1 fails `arrive_reg_count`. A
  `.relaxed` complete-tx completes the phase but carries none of the thread's earlier stores (`complete_tx_no_carry`,
  S:29389–29390); a reading of it as a release fails it.
-/

namespace Lachesis.Async

open Runner

def groupWaitSeesCopy : String :=
  "name a bulk copy to global completes at its group's wait: the issuer's later load reads the copy\nstatus PTX S:21287-21288, S:23078-23099, S:20841-20844\nexpect forbidden\nprogram clean\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n  ld.global.u32 %r1, [g];\nreads 0 0\n"

def groupNoWaitRaces : String :=
  "name a load of a bulk copy's global destination without its group's wait races with the copy\nstatus PTX S:20644-20647\nexpect bad\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  ld.global.u32 %r1, [g];\n"

def waitOneFirstGroup : String :=
  "name wait_group 1 completes the older of two groups: the load of the first copy's destination reads it\nstatus PTX S:23078-23082\nexpect forbidden\nprogram clean\ndecl .global .align 16 .u32 g[4];\ndecl .global .align 16 .u32 h[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.global.shared::cta.bulk_group [h], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 1;\n  ld.global.u32 %r1, [g];\nreads 0 0\n"

def waitOneSecondRaces : String :=
  "name wait_group 1 leaves the newest group pending: a load of the second copy's destination races\nstatus PTX S:23078-23082\nexpect bad\ndecl .global .align 16 .u32 g[4];\ndecl .global .align 16 .u32 h[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.global.shared::cta.bulk_group [h], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 1;\n  ld.global.u32 %r1, [h];\n"

def readWaitSourceReuse (fence : String) : String :=
  "name wait_group.read completes the copy's read: a later store to its source is ordered after it through a proxy fence\nstatus PTX S:23095-23099\nexpect allowed\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group.read 0;\n" ++
  fence ++ "  st.shared.u32 [s], 1;\n"

def readWaitDestRaces : String :=
  "name wait_group.read does not complete the copy's write: a load of its destination races\nstatus PTX S:23095-23099\nexpect bad\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], 16;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group.read 0;\n  ld.global.u32 %r1, [g];\n"

def ownRankCopy : String :=
  "name An own-rank shared-to-shared bulk copy faults without cluster dimensions\nrecords T158; hardware/index/async-transfers.md:18\nstatus HW+ (the launch faults) · B\nnote T158: one CTA's thread copies 16 bytes between two of its own shared buffers by cp.async.bulk.shared::cluster.shared::cta (refused by name, D98) completing on its barrier, waits and reads. The record's launch faults, so the expectation is bad (judged on the program); the reads line names the run a non-faulting copy would finish.\nnote Without cluster dimensions (an ordinary launch).\nexpect bad\n\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 16 .b8 a[16];\nlocal .shared .align 16 .b8 b[16];\nthread 0 0\n  mov.u32 %r0, 1;\n  st.shared.v4.u32 [a], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes [b], [a], 16, [bar];\n  LW:\n  mbarrier.test_wait.parity.acquire.cta.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [b];\nreads 0 1\n"

def cpAsyncWaitAll : String :=
  "name cp.async completes at wait_all (a commit, then a wait for group 0): the load reads the copy, not the earlier store\nstatus PTX S:21036-21039, S:20911-20912\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nthread 0 0\n  st.shared.u32 [s], 0;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.wait_all;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def cpAsyncUncommitted : String :=
  "name wait_group 0 without a commit waits for no group: the uncommitted cp.async races with the load\nstatus PTX S:21031-21041\nexpect bad\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nthread 0 0\n  st.shared.u32 [s], 0;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.wait_group 0;\n  ld.shared.u32 %r1, [s];\n"

def cpAsyncCommitWait : String :=
  "name cp.async, commit_group, wait_group 0: the load reads the copy\nstatus PTX S:20981-20984, S:21031-21035\nexpect forbidden\nprogram clean\ndecl .global .align 16 .u32 g[4] = {5, 5, 5, 5};\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  st.shared.u32 [s], 0;\n  cp.async.cg.shared.global [s], [g], 16;\n  cp.async.commit_group;\n  cp.async.wait_group 0;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def cpAsyncArriveNoinc : String :=
  "name cp.async.mbarrier.arrive.noinc: the arrive-on follows the thread's prior cp.async, so a true wait sees the copy\nstatus PTX S:29751-29756, S:29766-29769\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [s], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.noinc.shared::cta.b64 [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def cpAsyncArriveInc : String :=
  "name cp.async.mbarrier.arrive without .noinc first adds 1 to the pending count, so a count-1 phase completes only at both the thread's arrive and the arrive-on: a true wait sees the copy\nstatus PTX S:29751-29766\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [s], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def cpAsyncArriveIncAlone : String :=
  "name cp.async.mbarrier.arrive without .noinc alone changes a count-1 phase's pending count by none: its wait hangs\nstatus PTX S:29758-29766\nexpect bad\ndecl .global .u32 g = 5;\ndecl .global .u32 out;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def cpAsyncArriveIncLimit : String :=
  "name cp.async.mbarrier.arrive without .noinc on a phase already expecting 2^20 - 1 transactions takes the tx-count past its limit: undefined (D-CPTX)\nstatus PTX S:28813-28846, S:29761-29764\nexpect bad\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 1048575;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n"

def cpAsyncArriveIncBelowLimit : String :=
  "name cp.async.mbarrier.arrive without .noinc on a phase expecting 2^20 - 2 transactions takes the tx-count to its limit, not past it\nstatus PTX S:28813-28846\nexpect allowed\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 1048574;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n"

def cpAsyncArriveIncCountLimit : String :=
  "name cp.async.mbarrier.arrive without .noinc on a phase with 2^20 - 1 arrivals pending: its increment takes the pending count past its limit, undefined\nstatus PTX S:28834-28838, S:29761-29764\nexpect bad\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1048575;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n"

def cpAsyncArriveIncCountBelowLimit : String :=
  "name cp.async.mbarrier.arrive without .noinc on a phase with 2^20 - 2 arrivals pending: its increment takes the pending count to its limit, not past it\nstatus PTX S:28834-28838, S:29761-29764\nexpect allowed\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1048574;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n"

def cpArriveIncNegativeTx : String :=
  "name A complete_tx leaves the tx-count at -1; the thread's transaction of cp.async.mbarrier.arrive without .noinc, then its arrive, may complete the count-1 phase before the copy (D-CPTX), where PTX's pending count holds it open until the arrive-on\nstatus PTX S:28813-28846, S:28984-28996, S:29758-29760; the model D-CPTX\nnote By PTX's counts the program is clean and the stale read forbidden: the increment keeps the pending count at 1 past the thread's arrive until the arrive-on, after the copy, and the expect_tx brings the tx-count back to 0. In the model the thread's transaction brings the tx-count from -1 to 0, so its arrive may complete the phase before the copy; the expect_tx then lands in the next phase (window).\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [s], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 1;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def cpArriveIncSignalFirst : String :=
  "name A one-shot query after the thread's own arrive on a count-1 barrier, then cp.async.mbarrier.arrive without .noinc: its complete-tx follows no earlier instruction (S:7237-7240), so it may land before the arrive and hold the phase open until the thread's transaction lands; the query may answer false (D-CPTX), where PTX's pending count lets the arrive complete the phase\nstatus PTX S:29758-29760, S:7237-7240, S:28984-28996; T034 R17 (a thread's own arrive on a count-1 barrier visible to its next query, 0 false of 2.3e10); the model D-CPTX\nnote From the design's sep-opt1-vs-opt3b-later-plain-arrive-predebits-phase0. By either counting the program is bad [window] (a one-shot query is Prior to no later signal, so the form's updates in phase 1 are outside their window, D58); the false answer is admitted here and forbidden by PTX's counts.\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\ndecl .global .u32 out;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p0, [bar], 0;\n  selp.u32 %r0, 0, 1, %p0;\n  st.global.u32 [out], %r0;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\nfinal out = 1\n"

def cpArriveIncExpectTxOpen : String :=
  "name An expect_tx of 1 holds a count-1 phase open past the thread's arrive; cp.async.mbarrier.arrive without .noinc then: its complete-tx may land before the thread's transaction and complete the phase (D-CPTX), which PTX's counts never complete\nstatus PTX S:28984-28996, S:29758-29760, S:7237-7240; the model D-CPTX\nnote By PTX's counts the program is clean and the true answer forbidden: the increment and the arrive-on leave the pending count at 0, and the tx-count stays 1. In the model the complete-tx brings the tx-count from 1 to 0 before the thread's transaction lands, so the phase completes; the transaction then lands in the next phase (window).\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\ndecl .global .u32 out;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def expectTxHolds : String :=
  "name an expect-tx of 16 keeps a count-1 phase from completing at its one arrive\nstatus PTX S:28944-28946, S:28996-29002, S:29287-29290\nexpect forbidden\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 16;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def completeTxCompletes : String :=
  "name the thread's complete-tx of 16 after the expect-tx of 16 and the arrive completes the phase\nstatus PTX S:28951-28956, S:29370-29377\nexpect forbidden\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [bar], 16;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 16;\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 0\n"

def completeTxRange : String :=
  "name a complete-tx of 2^20 drives the tx-count out of its range (|tx| < 2^20): invalid\nstatus PTX S:28813-28846\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 1048576;\n"

def arriveRegCount : String :=
  "name an arrive whose count is a register holding 2 completes a count-2 phase\nstatus PTX S:29452-29455\nexpect allowed\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u32 %r2, 2;\n  mbarrier.init.shared::cta.b64 [bar], 2;\n  mbarrier.arrive.shared::cta.b64 _, [bar], %r2;\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def arriveRegCountZero : String :=
  "name an arrive whose count is a register holding 0 is undefined\nstatus PTX S:29474-29475, S:28812-28846\nexpect bad\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u32 %r2, 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar], %r2;\n"

def arriveExpectTxReg : String :=
  "name arrive.expect_tx with its transaction count in a register: the phase waits for that many bytes\nstatus PTX S:29462-29467\nexpect forbidden\nprogram clean\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u32 %r2, 16;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], %r2;\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def registerSize : String :=
  "name a bulk copy whose size is a register holding 16 copies 16 bytes: the load after the group's wait reads the copy\nstatus PTX S:21218-21220, S:21287-21288, S:23078-23099\nexpect forbidden\nprogram clean\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n  mov.u32 %r2, 16;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], %r2;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n  ld.global.u32 %r1, [g];\nreads 0 0\n"

def registerSizeEight : String :=
  "name a bulk copy whose size is a register holding 8, not a multiple of 16, is undefined\nstatus PTX S:21218-21220\nexpect bad\ndecl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .u32 s[4];\nthread 0 0\n  mov.u32 %r2, 8;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [s], %r2;\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"

def peerCopyRaces : String :=
  "name a bulk copy into a peer CTA's shared memory by a mapa'd register races with the peer's unordered load of it\nstatus PTX S:21264-21268, S:21281-21285\nexpect bad\ngrid 2\ncluster 2\ndecl .global .align 16 .u32 src[4] = {7, 7, 7, 7};\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 16 .u32 tile[4];\nthread 0 0\n  mapa.shared::cluster.u32 %r6, bar, 1;\n  mapa.shared::cluster.u32 %r8, tile, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%r8], [src], 16, [%r6];\nthread 1 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  ld.shared.u32 %r2, [tile];\n"

def completeTxNoCarry : String :=
  "name The thread's mbarrier.complete_tx.relaxed completes the phase but carries none of its earlier stores (S:29389-29390): the waiter's load races\nstatus PTX S:29370-29377, S:29389-29390\nexpect bad\nblock 64\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .u32 x;\nthread 0 0\n  st.shared.u32 [x], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.sync 0, 64;\n  mov.u32 %r0, 1;\n  st.shared.u32 [x], %r0;\n  mbarrier.complete_tx.relaxed.cta.shared::cta.b64 [bar], 16;\nthread 0 32\n  barrier.sync 0, 64;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [x];\nreads 1 0\n"

def cpArriveCoversCommitted : String :=
  "name cp.async.mbarrier.arrive.noinc tracks all prior cp.async, a committed one included (S:29751-29753): a true wait sees the copy\nstatus PTX S:29751-29756, S:7237-7239\nexpect forbidden\nprogram clean\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [s], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.commit_group;\n  cp.async.mbarrier.arrive.noinc.shared::cta.b64 [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [s];\nreads 0 0\n"

def waitGroupKinds : String :=
  "name cp.async.wait_group 1 counts only cp.async-groups: a later bulk commit does not make the cp.async group older (S:20981-20986, S:21031-21035, S:23033-23043)\nstatus PTX S:21031-21035\nexpect bad\ndecl .global .u32 g = 5;\nlocal .shared .align 4 .u32 s;\nthread 0 0\n  st.shared.u32 [s], 0;\n  cp.async.ca.shared.global [s], [g], 4;\n  cp.async.commit_group;\n  cp.async.bulk.commit_group;\n  cp.async.wait_group 1;\n  ld.shared.u32 %r1, [s];\nreads 0 5\n"

def cpArriveNotAfterStore : String :=
  "name cp.async.mbarrier.arrive.noinc's arrive-on is not ordered after the thread's other earlier instructions (S:7237-7240): a waiter's load of the issuer's plain store races\nstatus PTX S:7237-7240\nexpect bad\nblock 64\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .u32 x;\nthread 0 0\n  st.shared.u32 [x], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.sync 0, 64;\n  mov.u32 %r0, 1;\n  st.shared.u32 [x], %r0;\n  cp.async.mbarrier.arrive.noinc.shared::cta.b64 [bar];\nthread 0 32\n  barrier.sync 0, 64;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [x];\nreads 1 0\n"

def cpArriveIncNotAfterStore : String :=
  "name cp.async.mbarrier.arrive without .noinc: neither the increment nor the arrive-on is ordered after the thread's earlier store (S:7237-7240, S:29758-29760); a relaxed arrive completes the phase with the arrive-on, and the waiter's load races\nstatus PTX S:7237-7240, S:29758-29760\nexpect bad\nblock 64\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .u32 x;\nthread 0 0\n  st.shared.u32 [x], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.sync 0, 64;\n  mov.u32 %r0, 1;\n  st.shared.u32 [x], %r0;\n  cp.async.mbarrier.arrive.shared::cta.b64 [bar];\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [bar];\nthread 0 32\n  barrier.sync 0, 64;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [x];\nreads 1 0\n"

theorem group_wait_sees_copy : summary groupWaitSeesCopy = some ([], false) := by native_decide

theorem group_no_wait_races : summary groupNoWaitRaces = some (["race"], true) := by native_decide

theorem wait_one_first_group : summary waitOneFirstGroup = some ([], false) := by native_decide

theorem wait_one_second_races : summary waitOneSecondRaces = some (["race"], true) := by native_decide

theorem read_wait_source_reuse : summary (readWaitSourceReuse "  fence.proxy.async.shared::cta;\n") = some ([], true) := by
  native_decide

theorem read_wait_source_unfenced_races : summary (readWaitSourceReuse "") = some (["race"], true) := by native_decide

theorem read_wait_dest_races : summary readWaitDestRaces = some (["race"], true) := by native_decide

theorem register_size : summary registerSize = some ([], false) := by native_decide

theorem register_size_eight : summary registerSizeEight = some (["undefined"], true) := by native_decide

theorem own_rank_copy : summary ownRankCopy = some (["undefined"], true) := by native_decide

theorem cp_async_wait_all : summary cpAsyncWaitAll = some ([], false) := by native_decide

theorem cp_async_uncommitted : summary cpAsyncUncommitted = some (["race"], true) := by native_decide

theorem cp_async_commit_wait : summary cpAsyncCommitWait = some ([], false) := by native_decide

theorem cp_async_arrive_noinc : summary cpAsyncArriveNoinc = some ([], false) := by native_decide

theorem cp_async_arrive_inc : summary cpAsyncArriveInc = some ([], false) := by native_decide

theorem cp_async_arrive_inc_alone : summary cpAsyncArriveIncAlone = some (["hang"], false) := by native_decide

theorem cp_async_arrive_inc_limit : summary cpAsyncArriveIncLimit = some (["invalid"], true) := by native_decide

theorem cp_async_arrive_inc_below_limit : summary cpAsyncArriveIncBelowLimit = some ([], true) := by native_decide

theorem cp_async_arrive_inc_count_limit : summary cpAsyncArriveIncCountLimit = some (["invalid"], true) := by native_decide

theorem cp_async_arrive_inc_count_below_limit : summary cpAsyncArriveIncCountBelowLimit = some ([], true) := by
  native_decide

theorem cp_arrive_inc_negative_tx : summary cpArriveIncNegativeTx = some (["window", "race"], true) := by
  native_decide

theorem cp_arrive_inc_signal_first : summary cpArriveIncSignalFirst = some (["window"], true) := by
  native_decide

theorem cp_arrive_inc_expect_tx_open : summary cpArriveIncExpectTxOpen = some (["window"], true) := by
  native_decide

theorem expect_tx_holds : summary expectTxHolds = some ([], false) := by native_decide

theorem complete_tx_completes : summary completeTxCompletes = some ([], false) := by native_decide

theorem complete_tx_range : summary completeTxRange = some (["invalid"], true) := by native_decide

theorem arrive_reg_count : summary arriveRegCount = some ([], true) := by native_decide

theorem arrive_reg_count_zero : summary arriveRegCountZero = some (["undefined"], true) := by native_decide

theorem arrive_expect_tx_reg : summary arriveExpectTxReg = some ([], false) := by native_decide

theorem peer_copy_races : summary peerCopyRaces = some (["race", "lifetime", "leftover"], true) := by native_decide

theorem complete_tx_no_carry : summary completeTxNoCarry = some (["race"], true) := by native_decide

theorem cp_arrive_covers_committed : summary cpArriveCoversCommitted = some ([], false) := by native_decide

theorem wait_group_kinds : summary waitGroupKinds = some (["race"], true) := by native_decide

theorem cp_arrive_not_after_store : summary cpArriveNotAfterStore = some (["race"], true) := by native_decide

theorem cp_arrive_inc_not_after_store : summary cpArriveIncNotAfterStore = some (["race"], true) := by native_decide

#print axioms group_wait_sees_copy
#print axioms group_no_wait_races
#print axioms wait_one_first_group
#print axioms wait_one_second_races
#print axioms read_wait_source_reuse
#print axioms read_wait_source_unfenced_races
#print axioms read_wait_dest_races
#print axioms register_size
#print axioms register_size_eight
#print axioms own_rank_copy
#print axioms cp_async_wait_all
#print axioms cp_async_uncommitted
#print axioms cp_async_commit_wait
#print axioms cp_async_arrive_noinc
#print axioms cp_async_arrive_inc
#print axioms cp_async_arrive_inc_alone
#print axioms cp_async_arrive_inc_limit
#print axioms cp_async_arrive_inc_below_limit
#print axioms cp_async_arrive_inc_count_limit
#print axioms cp_async_arrive_inc_count_below_limit
#print axioms cp_arrive_inc_negative_tx
#print axioms cp_arrive_inc_signal_first
#print axioms cp_arrive_inc_expect_tx_open
#print axioms expect_tx_holds
#print axioms complete_tx_completes
#print axioms complete_tx_range
#print axioms arrive_reg_count
#print axioms arrive_reg_count_zero
#print axioms arrive_expect_tx_reg
#print axioms peer_copy_races
#print axioms complete_tx_no_carry
#print axioms cp_arrive_covers_committed
#print axioms wait_group_kinds
#print axioms cp_arrive_not_after_store
#print axioms cp_arrive_inc_not_after_store

end Lachesis.Async
