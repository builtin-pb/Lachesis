import Tests.Ins
import Proofs.Kit.Walk

/-!
# CLC: one unit per destination, decided on programs

Work that lands at several CTAs is one unit per destination (`Rec`, `Env.dests`): a multicast bulk copy
(`Instr.cpBulk`'s mask, S:21290–21297) and `clusterlaunchcontrol.try_cancel` (`Instr.tryCancel`, S:30321–30379), whose
response `query_cancel` reads on D75's fields (`Instr.clcQuery`, `Front.clcField`, `Front.clcSuccess`). Each rule on small programs,
decided through the checker (`Runner.summary`: the program's faults and whether its outcome is admitted), the reading
PTX gives admitted and a plausible wrong one's not:

* **A mask bit is the destination's rank** (S:21291–21294): `mc_own` (mask 1 copies into the executing CTA, rank 0:
  its own completion orders the copy before its read, which reads the new word, never the old; a reading of bit 0 as
  another rank, or as none, would hang or admit the old); `mc_rank` (a bit for a rank outside a cluster of two has no
  step: the run is undefined).
* **A destination's completion reports its own write alone** (S:21295–21297; T1054, T823: `litmus/inherent/I14b-*`):
  `mc_peer` (after only its own destination's completion the issuer reads the peer's chunk old, and that read races
  with the peer destination's write; one unit for both destinations would make its completion report the peer's write
  too, ordering it before the read: old excluded, no race). The peer side, a destination's own wait ordering its own
  write, is not decided here: on this base a peer's acquiring wait on its own completion of any copy into its CTA races
  with the copy's write (a unicast twin races alike at the base; `ctaOf` places a unit's events at the issuer's CTA;
  open: a unit's shared-memory access performed in the CTA holding the bytes).
* **A success names a cluster that has not started** (S:30336–30337; `Front.clcAnswer`, `Prog.Scheduled`): `tc_success` (in a grid
  of two one-CTA clusters, the thread's own CTA 0 running, a success names CTA 1, never CTA 0; a failure is admitted).
* **The response's completion carries it to generic readers** (D-CLCF, `Instr.tryCancel`): `tc_fence` (the issuer's
  generic store to the slot, fenced by `fence.proxy.async.shared::cta`, is never read after the acquiring wait, whose
  read returns the response's, `tc_fence_response`; without the fence the store races with the response's async write,
  `tc_nofence`).
* **`.multicast::cluster::all` signals every CTA of the cluster** (S:30362–30365): `tcAll` (CTA 1's wait on its own
  mbarrier completes, CTA 0 reading the success; a reading signalling the issuer's CTA alone would hang CTA 1),
  `tc_all`.
* **`query_cancel` reads D75's fields** (`Instr.clcQuery`, `Front.clcField`, `Front.clcSuccess`, S:30500–30512): `query` (`is_canceled` bit 64,
  `get_first_ctaid` `x` bits 0–31, `y` 32–47, `z` 48–63, the `.v4` form the three, a fourth unspecified; `y` as the
  second 32-bit word not; on a failed response, whose bit 64 is clear, unpredicated `get_first_ctaid` in scalar or `.v4`
  form has no step, S:30511–30512, certified `¬Safe` by `Test.certified` in `q_fail_not_safe`, while
  predicating it on `is_canceled`'s predicate is clean).
* **Only clusters that start have threads; no two successes name one cluster** (S:30336–30344, `Prog.Scheduled`):
  `tc_three` (in a grid of three one-CTA clusters, CTA 0's success may name CTA 2 while CTA 1 runs, and CTA 2 then
  never runs), `tc_twice` (requests from CTAs 0 and 1 never both name CTA 2), `tc_claimed` (CTA 0 writes the tile of
  the CTA its success names, which never runs its own store: clean, where judging runs of every thread of the grid,
  `Prog.Runs` without `Prog.Scheduled`, finds the two stores racing; writing the tile on a failure too races).
* **A hang's thread whose events are all done has exited, or a done request cancelled its cluster** (S:30336–30337,
  `Prog.Hangs`): `tc_wait_claim` (a request after a wait for CTA 1 cancels nothing before it: no hang), `tc_claim_wait`
  (a request before it may cancel CTA 1: a hang).
* **A `try_cancel` operand outside the issuer's `.shared::cta` window has no step** (S:30350–30352, `Env.dests`):
  `tc_foreign` (`tcAll` with the response's address a peer's, from `mapa`: bad, where a reading mapping the operand
  before testing its window lands the response in CTA 1 and certifies the program clean).
* **A `try_cancel` unless ordered before its CTA's observation of a failed response faults** (S:30378–30379,
  `Exec.RetryCancel`): eight programs separating each part (`tc_again_same`: same thread, bad, certified `¬Safe`
  directly over the model by `Cert.not_safe _ .wrong` in `tc_again_same_not_safe`; `tc_again_peer_bar`: another thread
  of the CTA told by a barrier, bad; `tc_again_unordered`: another thread with no order between the second request and
  the failed response's read, bad, separating `¬BaseOrBefore i₂ rd` from `BaseOrBefore rd i₂`; `tc_wait_unread`: the failure's
  completion waited for, its response never read, clean; `tc_two_in_flight`: two requests in flight before either
  response is read, allowed and clean; `tc_in_flight_before`: another thread's request ordered before the failed
  response's read in `Before` alone through its unit's completion and a `.relaxed.cta` mbarrier arrival, clean,
  separating `¬BaseOrBefore i₂ rd` from `¬BaseCause i₂ rd`, `¬Cause i₂ rd` and `¬po i₂ rd`; `tc_success_then_again`: a succeeded
  response observed, then a second request, clean; `tc_other_cta`: a failure observed in CTA 0 of a two-CTA cluster,
  cluster barrier, request by CTA 1, clean).
-/

namespace Lachesis.Clc

open Lachesis Runner

def mcOwn : String :=
  "name mc-own-new\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "decl .global .align 16 .b8 src[16];\n" ++
  "local .shared .align 8 .b64 M;\n" ++
  "local .shared .align 16 .b8 buf[16];\n" ++
  "local .reg .b16 %rs<4>;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r0, 1;\n" ++
  "  st.global.v4.u32 [src], {%r0, %r0, %r0, %r0};\n" ++
  "  fence.proxy.async.global;\n" ++
  "  mov.u32 %r9, 0;\n" ++
  "  st.shared.u32 [buf], %r9;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [M], 16;\n" ++
  "  mov.u16 %rs0, 1;\n" ++
  "  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [buf], [src], 16, [M], %rs0;\n" ++
  "  LW:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra LW;\n" ++
  "  ld.shared.u32 %r1, [buf];\n" ++
  "reads 0 1\n"

def mcPeer : String :=
  "name mc-peer-old\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "decl .global .align 16 .u32 src[4] = {1, 1, 1, 1};\n" ++
  "decl .global .u32 ready;\n" ++
  "decl .global .u32 done;\n" ++
  "local .shared .align 8 .b64 M;\n" ++
  "local .shared .align 16 .b8 buf[16];\n" ++
  "local .reg .b16 %rs<4>;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r9, 0;\n" ++
  "  st.shared.u32 [buf], %r9;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [M], 16;\n" ++
  "  mov.u32 %r7, buf;\n" ++
  "  mapa.shared::cluster.u32 %r8, %r7, 1;\n" ++
  "  LR:\n" ++
  "  ld.acquire.cluster.global.u32 %r3, [ready];\n" ++
  "  setp.eq.u32 %p2, %r3, 1;\n" ++
  "  @!%p2 bra LR;\n" ++
  "  mov.u16 %rs0, 3;\n" ++
  "  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [buf], [src], 16, [M], %rs0;\n" ++
  "  LW:\n" ++
  "  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra LW;\n" ++
  "  ld.shared::cluster.u32 %r1, [%r8];\n" ++
  "  st.release.cluster.global.u32 [done], 1;\n" ++
  "thread 1 0\n" ++
  "  mov.u32 %r0, 0;\n" ++
  "  st.shared.u32 [buf], %r0;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [M], 16;\n" ++
  "  st.release.cluster.global.u32 [ready], 1;\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  LD:\n" ++
  "  ld.acquire.cluster.global.u32 %r3, [done];\n" ++
  "  setp.eq.u32 %p2, %r3, 1;\n" ++
  "  @!%p2 bra LD;\n" ++
  "reads 0 1 0\n"

def mcRank : String :=
  "name mc-rank\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "decl .global .align 16 .b8 src[16];\n" ++
  "local .shared .align 8 .b64 M;\n" ++
  "local .shared .align 16 .b8 buf[16];\n" ++
  "local .reg .b16 %rs<4>;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r0, 1;\n" ++
  "  st.global.v4.u32 [src], {%r0, %r0, %r0, %r0};\n" ++
  "  fence.proxy.async.global;\n" ++
  "  mov.u32 %r9, 0;\n" ++
  "  st.shared.u32 [buf], %r9;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [M], 16;\n" ++
  "  fence.mbarrier_init.release.cluster;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "  mov.u16 %rs0, 5;\n" ++
  "  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [buf], [src], 16, [M], %rs0;\n" ++
  "  LW:\n" ++
  "  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra LW;\n" ++
  "  ld.shared.u32 %r1, [buf];\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "thread 1 0\n" ++
  "  mov.u32 %r0, 0;\n" ++
  "  st.shared.u32 [buf], %r0;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [M], 16;\n" ++
  "  fence.mbarrier_init.release.cluster;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "reads 0 1\n"

def tcX : String :=
  "name tc-x\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "decl .global .u32 ok;\n" ++
  "decl .global .u32 x;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  st.global.u32 [ok], %r1;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [x], %r2;\n" ++
  "final ok = 1\n" ++
  "final x = 1\n"

def tcFail : String :=
  "name tc-x\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "decl .global .u32 ok;\n" ++
  "decl .global .u32 x;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  st.global.u32 [ok], %r1;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [x], %r2;\n" ++
  "final ok = 2\n" ++
  "final x = 99\n"

def tcFence : String :=
  "name tc-fence1\n" ++
  "expect forbidden\n" ++
  "grid 1\n" ++
  "decl .global .u32 c;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 full;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r2, 7;\n" ++
  "  st.shared.u32 [resp+8], %r2;\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.init.shared::cta.b64 [full], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [full], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [full];\n" ++
  "  LF:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [full], 0;\n" ++
  "  @!%p1 bra LF;\n" ++
  "  ld.shared.u32 %r6, [resp+8];\n" ++
  "  st.global.u32 [c], %r6;\n" ++
  "final c = 7\n"

def tcNoFence : String :=
  "name tc-nofence1\n" ++
  "expect allowed\n" ++
  "grid 1\n" ++
  "decl .global .u32 c;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 full;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r2, 7;\n" ++
  "  st.shared.u32 [resp+8], %r2;\n" ++
  "  mbarrier.init.shared::cta.b64 [full], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [full], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [full];\n" ++
  "  LF:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [full], 0;\n" ++
  "  @!%p1 bra LF;\n" ++
  "  ld.shared.u32 %r6, [resp+8];\n" ++
  "  st.global.u32 [c], %r6;\n" ++
  "final c = 7\n"

def tcAll : String :=
  "name tc-all-wait\n" ++
  "expect allowed\n" ++
  "grid 4\n" ++
  "cluster 2\n" ++
  "decl .global .u32 ready;\n" ++
  "decl .global .u32 x0;\n" ++
  "decl .global .u32 x1;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  LR:\n" ++
  "  ld.acquire.cluster.global.u32 %r3, [ready];\n" ++
  "  setp.eq.u32 %p2, %r3, 1;\n" ++
  "  @!%p2 bra LR;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.u32 %r1, [resp];\n" ++
  "  st.global.u32 [x0], %r1;\n" ++
  "thread 1 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  st.release.cluster.global.u32 [ready], 1;\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "final x0 = 2\n"

def qLayout : String :=
  "name q-layout\n" ++
  "expect allowed\n" ++
  "decl .global .u32 x;\n" ++
  "decl .global .u32 y;\n" ++
  "decl .global .u32 z;\n" ++
  "decl .global .u32 ok;\n" ++
  "decl .global .u32 vx;\n" ++
  "decl .global .u32 vy;\n" ++
  "decl .global .u32 vz;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "thread 0 0\n" ++
  "  mov.b64 %rd1, 0x0006000500000003;\n" ++
  "  mov.b64 %rd2, 1;\n" ++
  "  mov.b128 %rq0, {%rd1, %rd2};\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq0;\n" ++
  "  selp.u32 %r0, 1, 2, %p1;\n" ++
  "  st.global.u32 [ok], %r0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r1, %rq0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::y.b32.b128 %r2, %rq0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::z.b32.b128 %r3, %rq0;\n" ++
  "  st.global.u32 [x], %r1;\n" ++
  "  st.global.u32 [y], %r2;\n" ++
  "  st.global.u32 [z], %r3;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128 {%r4, %r5, %r6, _}, %rq0;\n" ++
  "  st.global.u32 [vx], %r4;\n" ++
  "  st.global.u32 [vy], %r5;\n" ++
  "  st.global.u32 [vz], %r6;\n" ++
  "final ok = 1\n" ++
  "final x = 3\n" ++
  "final y = 5\n" ++
  "final z = 6\n" ++
  "final vx = 3\n" ++
  "final vy = 5\n" ++
  "final vz = 6\n"

def qScalar : String :=
  "name q-scalar\n" ++
  "expect allowed\n" ++
  "decl .global .u32 x;\n" ++
  "decl .global .u32 y;\n" ++
  "decl .global .u32 z;\n" ++
  "decl .global .u32 ok;\n" ++
  "decl .global .u32 vx;\n" ++
  "decl .global .u32 vy;\n" ++
  "decl .global .u32 vz;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "thread 0 0\n" ++
  "  mov.b64 %rd1, 0x0006000500000003;\n" ++
  "  mov.b64 %rd2, 1;\n" ++
  "  mov.b128 %rq0, {%rd1, %rd2};\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq0;\n" ++
  "  selp.u32 %r0, 1, 2, %p1;\n" ++
  "  st.global.u32 [ok], %r0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r1, %rq0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::y.b32.b128 %r2, %rq0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::z.b32.b128 %r3, %rq0;\n" ++
  "  st.global.u32 [x], %r1;\n" ++
  "  st.global.u32 [y], %r2;\n" ++
  "  st.global.u32 [z], %r3;\n" ++
  "final ok = 1\n" ++
  "final x = 3\n" ++
  "final y = 5\n" ++
  "final z = 6\n"

def qFail : String :=
  "name q-fail\n" ++
  "expect bad\n" ++
  "decl .global .u32 x;\n" ++
  "decl .global .u32 ok;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "thread 0 0\n" ++
  "  mov.b64 %rd1, 0x0006000500000003;\n" ++
  "  mov.b64 %rd2, 2;\n" ++
  "  mov.b128 %rq0, {%rd1, %rd2};\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq0;\n" ++
  "  selp.u32 %r0, 1, 2, %p1;\n" ++
  "  st.global.u32 [ok], %r0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r1, %rq0;\n" ++
  "  st.global.u32 [x], %r1;\n" ++
  "final ok = 2\n" ++
  "final x = 0\n"

def qFailV4 : String :=
  "name q-fail-v4\n" ++
  "expect bad\n" ++
  "decl .global .u32 vx;\n" ++
  "decl .global .u32 ok;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "thread 0 0\n" ++
  "  mov.b64 %rd1, 0x0006000500000003;\n" ++
  "  mov.b64 %rd2, 2;\n" ++
  "  mov.b128 %rq0, {%rd1, %rd2};\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq0;\n" ++
  "  selp.u32 %r0, 1, 2, %p1;\n" ++
  "  st.global.u32 [ok], %r0;\n" ++
  "  clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128 {%r4, %r5, %r6, _}, %rq0;\n" ++
  "  st.global.u32 [vx], %r4;\n" ++
  "final ok = 2\n" ++
  "final vx = 0\n"

def qFailPred : String :=
  "name q-fail-pred\n" ++
  "expect allowed\n" ++
  "decl .global .u32 x;\n" ++
  "decl .global .u32 vx;\n" ++
  "decl .global .u32 ok;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "thread 0 0\n" ++
  "  mov.b64 %rd1, 0x0006000500000003;\n" ++
  "  mov.b64 %rd2, 2;\n" ++
  "  mov.b128 %rq0, {%rd1, %rd2};\n" ++
  "  mov.u32 %r1, 99;\n" ++
  "  mov.u32 %r4, 99;\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq0;\n" ++
  "  selp.u32 %r0, 1, 2, %p1;\n" ++
  "  st.global.u32 [ok], %r0;\n" ++
  "  @%p1 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r1, %rq0;\n" ++
  "  @%p1 clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128 {%r4, %r5, %r6, _}, %rq0;\n" ++
  "  st.global.u32 [x], %r1;\n" ++
  "  st.global.u32 [vx], %r4;\n" ++
  "final ok = 2\n" ++
  "final x = 99\n" ++
  "final vx = 99\n"

def tcThree : String :=
  "name try_cancel from one of two started one-CTA clusters claims the third, which never runs\n" ++
  "expect allowed\n" ++
  "grid 3\n" ++
  "cluster 1\n" ++
  "decl .global .u32 ok;\n" ++
  "decl .global .u32 x;\n" ++
  "decl .global .u32 ran1;\n" ++
  "decl .global .u32 ran2;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [ok], %r1;\n" ++
  "  st.global.u32 [x], %r2;\n" ++
  "thread 1 0\n" ++
  "  st.global.u32 [ran1], 1;\n" ++
  "thread 2 0\n" ++
  "  st.global.u32 [ran2], 1;\n" ++
  "final ok = 1\n" ++
  "final x = 2\n" ++
  "final ran1 = 1\n" ++
  "final ran2 = 0\n"

def tcTwice : String :=
  "name two try_cancel successes from two clusters never name one cluster\n" ++
  "expect forbidden\n" ++
  "grid 3\n" ++
  "cluster 1\n" ++
  "decl .global .u32 ok0;\n" ++
  "decl .global .u32 x0;\n" ++
  "decl .global .u32 ok1;\n" ++
  "decl .global .u32 x1;\n" ++
  "decl .global .u32 ran2;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [ok0], %r1;\n" ++
  "  st.global.u32 [x0], %r2;\n" ++
  "thread 1 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [ok1], %r1;\n" ++
  "  st.global.u32 [x1], %r2;\n" ++
  "thread 2 0\n" ++
  "  st.global.u32 [ran2], 1;\n" ++
  "final ok0 = 1\n" ++
  "final x0 = 2\n" ++
  "final ok1 = 1\n" ++
  "final x1 = 2\n"

/-- CTA 0 waits for CTA 1's flag, then claims (`litmus/admission/clc-try-cancel-after-wait-cancels-nothing-before`). -/
def tcWaitClaim : String :=
  "name a request made after CTA 0 sees CTA 1's flag cancels nothing before it: no hang\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 1\n" ++
  "decl .global .u32 flag;\n" ++
  "decl .global .u32 ok;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  LF:\n" ++
  "  ld.acquire.gpu.global.u32 %r0, [flag];\n" ++
  "  setp.eq.u32 %p0, %r0, 0;\n" ++
  "  @%p0 bra LF;\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  st.global.u32 [ok], %r1;\n" ++
  "thread 1 0\n" ++
  "  st.release.gpu.global.u32 [flag], 1;\n" ++
  "final ok = 2\n"

/-- `tcWaitClaim` with the claim before the wait for the flag. -/
def tcClaimWait : String :=
  "name a request made before CTA 0 waits for CTA 1's flag may cancel CTA 1: a hang\n" ++
  "expect bad\n" ++
  "grid 2\n" ++
  "cluster 1\n" ++
  "decl .global .u32 flag;\n" ++
  "decl .global .u32 ok;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  st.global.u32 [ok], %r1;\n" ++
  "  LF:\n" ++
  "  ld.acquire.gpu.global.u32 %r0, [flag];\n" ++
  "  setp.eq.u32 %p0, %r0, 0;\n" ++
  "  @%p0 bra LF;\n" ++
  "thread 1 0\n" ++
  "  st.release.gpu.global.u32 [flag], 1;\n" ++
  "final ok = 2\n"

/-- CTA 0 claims once and, on a success, writes the tile of the CTA it names, CTA 1, whose own store to the tile never
runs (`litmus/admission/clc-try-cancel-claimed-cluster-never-runs-its-store`). -/
def tcClaimed : String :=
  "name a cluster a try_cancel claims never runs its store\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 1\n" ++
  "decl .global .u32 ok1;\n" ++
  "decl .global .u32 cta1;\n" ++
  "decl .global .u32 tile1;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  st.global.u32 [ok1], %r1;\n" ++
  "  mov.u32 %r2, 99;\n" ++
  "  @%p2 clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 %r2, %rq0;\n" ++
  "  st.global.u32 [cta1], %r2;\n" ++
  "  @%p2 st.global.u32 [tile1], 42;\n" ++
  "thread 1 0\n" ++
  "  st.global.u32 [tile1], 7;\n" ++
  "final ok1 = 1\n" ++
  "final cta1 = 1\n" ++
  "final tile1 = 42\n"

/-- `tcAll` with the response operand CTA 1's address of `resp` (`mapa`), outside the issuer's `.shared::cta` window. -/
def tcForeign : String :=
  (tcAll.replace "name tc-all-wait" "name tc-foreign").replace "  clusterlaunchcontrol.try_cancel"
    "  mov.u32 %r5, resp;\n  mapa.shared::cluster.u32 %r4, %r5, 1;\n  clusterlaunchcontrol.try_cancel"
  |>.replace "[resp], [mbar]" "[%r4], [mbar]" |>.replace "expect allowed" "expect bad"

/-- Mask 1: the copy lands in the executing CTA, read new after its own completion, never old. -/
theorem mc_own : summary mcOwn = some ([], true) ∧ summary (mcOwn.replace "reads 0 1" "reads 0 0") = some ([], false) := by
  constructor <;> native_decide

/-- Mask 3: after only its own destination's completion the issuer reads the peer's chunk old, racing. -/
theorem mc_peer : summary mcPeer = some (["race"], true) := by native_decide

/-- Mask 5 in a cluster of two: rank 2 has no address, so the copy has no step: the run is undefined, and rank
0 rests there, so rank 1 waits for the copy's completion for good (`Prog.Hangs`). -/
theorem mc_rank : summary mcRank = some (["hang", "undefined"], true) := by native_decide

/-- A success names CTA 1, never the running CTA 0; a failure is admitted. -/
theorem tc_success : summary tcX = some ([], true) ∧ summary (tcX.replace "final x = 1" "final x = 0") = some ([], false) ∧
    summary tcFail = some ([], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- Behind the issuer's proxy fence its store is never read after the wait, the response's word is. -/
theorem tc_fence : summary tcFence = some ([], false) := by native_decide

theorem tc_fence_response : summary (tcFence.replace "final c = 7" "final c = 0") = some ([], true) := by native_decide

/-- Without the fence the store races with the response's async write. -/
theorem tc_nofence : summary tcNoFence = some (["race"], true) := by native_decide

/-- The multicast response completes CTA 1's wait on its own mbarrier: no hang, CTA 0 reading the success. -/
theorem tc_all : summary tcAll = some ([], true) := by native_decide

/-- The query's fields at D75's bits, `y` not the second 32-bit word; the `.v4` form the three (its fourth the sink
`_`, writing nothing); on a failed response (`%rd2 = 2`: bit 64 clear, bit 65 set) unpredicated `get_first_ctaid` in
scalar or `.v4` form has no step (undefined, S:30511–30512, certified directly by `q_fail_not_safe`), while
`@%p1 get_first_ctaid` predicated on `is_canceled` is clean. -/
theorem query : summary qScalar = some ([], true) ∧
    summary (qScalar.replace "final y = 5" "final y = 393221") = some ([], false) ∧
    summary qLayout = some ([], true) ∧
    summary qFail = some (["undefined"], true) ∧
    summary qFailV4 = some (["undefined"], true) ∧
    summary qFailPred = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 20000000 in
/-- In a grid of three one-CTA clusters, CTA 0's request may cancel CTA 2 while CTA 1 runs: the success names CTA 2,
which never runs (no `ran2`), CTA 1's write lands. A reading where a claimed cluster still runs would admit `ran2 = 1`
with the success. -/
theorem tc_three : summary tcThree = some ([], true) ∧
    summary (tcThree.replace "final ran2 = 0" "final ran2 = 1") = some ([], false) := by
  refine ⟨?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 40000000 in
/-- Two requests from CTAs 0 and 1 never both succeed naming CTA 2 (S:30342–30344); one success and one failure are
admitted. A reading without the at-most-once clause admits the double claim. -/
theorem tc_twice : summary tcTwice = some ([], false) ∧
    summary ((tcTwice.replace "final ok1 = 1" "final ok1 = 2").replace "final x1 = 2" "final x1 = 99") =
      some ([], true) := by
  refine ⟨?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 20000000 in
/-- CTA 0's success names CTA 1 and CTA 0 then writes CTA 1's tile: no race, since a cancelled cluster's threads have
no record (`Prog.Scheduled`, part of `Prog.Runs`), so no run holds CTA 1's store with CTA 0's. Judging runs of every
thread of the grid would find the two stores racing and call every claiming loop racy. Writing the tile on a failure
too, when CTA 1 runs, races. -/
theorem tc_claimed : summary tcClaimed = some ([], true) ∧
    summary (tcClaimed.replace "  @%p2 st.global.u32 [tile1], 42;" "  st.global.u32 [tile1], 42;") =
      some (["race"], true) := by
  refine ⟨?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 20000000 in
/-- A request made after CTA 0 sees CTA 1's flag finds CTA 1 started: it fails, and nothing hangs, since a hang's
thread whose events are all done has exited or a done request cancelled its cluster (`Prog.Hangs`), so CTA 1's
absence never precedes the request; a success is never read.
A reading of the hang over the runs alone (CTA 1 absent while CTA 0 waits for its flag) judges this program hanging. -/
theorem tc_wait_claim : summary tcWaitClaim = some ([], true) ∧
    summary (tcWaitClaim.replace "final ok = 2" "final ok = 1") = some ([], false) := by
  refine ⟨?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 20000000 in
/-- A request made before CTA 0 waits for CTA 1's flag may cancel CTA 1, which never starts: CTA 0 waits for good, a
hang. A reading where every CTA of the grid is resident (no cancelled cluster) finds none. -/
theorem tc_claim_wait : summary tcClaimWait = some (["hang"], true) := by native_decide

/-- A response operand outside the issuer's `.shared::cta` window: the program is bad (`expect bad` marked a pass). -/
theorem tc_foreign : (Ins.mark tcForeign).map (·.1) = some "PASS" := by native_decide

/-- (1) Same thread: CTA 0 reads its failed response (`grid 1`), then issues a second `try_cancel`. -/
def tcAgainSame : String :=
  "name tc-again-same\n" ++
  "expect bad\n" ++
  "grid 1\n" ++
  "cluster 1\n" ++
  "decl .global .u32 done;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 1;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  st.global.u32 [done], 1;\n" ++
  "final done = 1\n"

/-- (2) Another thread of the same CTA, told by `barrier.sync 0` after the failed response is read. -/
def tcAgainPeerBar : String :=
  "name tc-again-peer-bar\n" ++
  "expect bad\n" ++
  "grid 1\n" ++
  "cluster 1\n" ++
  "block 64\n" ++
  "decl .global .u32 done;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp0[16];\n" ++
  "local .shared .align 16 .b8 resp1[16];\n" ++
  "local .shared .align 8 .b64 mbar0;\n" ++
  "local .shared .align 8 .b64 mbar1;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar0], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar0], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp0], [mbar0];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar0], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp0];\n" ++
  "  barrier.sync 0;\n" ++
  "thread 0 32\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar1], 1;\n" ++
  "  barrier.sync 0;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar1], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp1], [mbar1];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar1], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  st.global.u32 [done], 1;\n" ++
  "final done = 1\n"

/-- (3) Another thread of the same CTA, with no order between the second request and the failed response's read
(`tcAgainPeerBar` without `barrier.sync 0`): `¬BaseOrBefore i₂ rd` holds, so the program faults (`expect bad`), where the
positive reading `BaseOrBefore rd i₂` calls it clean. -/
def tcAgainUnordered : String :=
  (tcAgainPeerBar.replace "name tc-again-peer-bar" "name tc-again-unordered").replace "  barrier.sync 0;\n" ""

/-- (4) The failure's mbarrier completion is waited for, its response bytes never read (`tcAgainSame` without `ld`). -/
def tcWaitUnread : String :=
  (tcAgainSame.replace "name tc-again-same" "name tc-wait-unread").replace "expect bad" "expect allowed"
  |>.replace "  ld.shared.b128 %rq0, [resp];\n" ""

/-- (5) Two `try_cancel` requests in flight before either response is read: none was observed before the second issue. -/
def tcTwoInFlight : String :=
  "name tc-two-in-flight\n" ++
  "expect allowed\n" ++
  "grid 1\n" ++
  "cluster 1\n" ++
  "decl .global .u32 ok0;\n" ++
  "decl .global .u32 ok1;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp0[16];\n" ++
  "local .shared .align 16 .b8 resp1[16];\n" ++
  "local .shared .align 8 .b64 mbar0;\n" ++
  "local .shared .align 8 .b64 mbar1;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar0], 1;\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar1], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar0], 16;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar1], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp0], [mbar0];\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp1], [mbar1];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar0], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar1], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  ld.shared.b128 %rq0, [resp0];\n" ++
  "  ld.shared.b128 %rq1, [resp1];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p3, %rq1;\n" ++
  "  selp.u32 %r1, 1, 2, %p2;\n" ++
  "  selp.u32 %r2, 1, 2, %p3;\n" ++
  "  st.global.u32 [ok0], %r1;\n" ++
  "  st.global.u32 [ok1], %r2;\n" ++
  "final ok0 = 2\n" ++
  "final ok1 = 2\n"

/-- (6) A succeeded response observed, then a second `try_cancel` (a production kernel's claim loop: exits on failure,
requests again only on success). -/
def tcSuccessThenAgain : String :=
  "name tc-success-then-again\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 1\n" ++
  "decl .global .u32 second;\n" ++
  "decl .global .u32 tile1;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  fence.proxy.async.shared::cta;\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p2, %rq0;\n" ++
  "  @!%p2 bra END;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 1;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  ld.shared.b128 %rq1, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p3, %rq1;\n" ++
  "  selp.u32 %r1, 1, 2, %p3;\n" ++
  "  st.global.u32 [second], %r1;\n" ++
  "  st.global.u32 [tile1], 42;\n" ++
  "  END:\n" ++
  "thread 1 0\n" ++
  "  st.global.u32 [tile1], 7;\n" ++
  "final second = 2\n" ++
  "final tile1 = 42\n"

/-- (7) A failure observed in CTA 0, then after a cluster barrier a `try_cancel` issued by CTA 1 in the same two-CTA
cluster (`ctaOf` distinguishes the two, where `cluOf` or grid scope would not). -/
def tcOtherCta : String :=
  "name tc-other-cta\n" ++
  "expect allowed\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "decl .global .u32 done;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp[16];\n" ++
  "local .shared .align 8 .b64 mbar;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  ld.shared.b128 %rq0, [resp];\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "thread 1 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar], 1;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mbar];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  st.global.u32 [done], 1;\n" ++
  "final done = 1\n"

/-- (8) Separating `¬BaseOrBefore i₂ rd` from `¬BaseCause i₂ rd`, `¬Cause i₂ rd` and `¬po i₂ rd`: warp 1 issues `i₂` (`[resp1]` is
never read), waits `.acquire.cta` on `[mbar1]`, and arrives `.relaxed.cta` on `[hand]`; warp 0 waits `.acquire.cta` on
`[hand]` before reading failed `[resp0]` (`rd`), so `Before i₂ rd` (`BaseOrBefore i₂ rd`) holds in every admitted execution
while `BaseCause i₂ rd`, `Cause i₂ rd` and `po i₂ rd` do not. -/
def tcInFlightBefore : String :=
  "name tc-in-flight-before\n" ++
  "expect allowed\n" ++
  "grid 1\n" ++
  "cluster 1\n" ++
  "block 64\n" ++
  "decl .global .u32 done;\n" ++
  "local .reg .b128 %rq<2>;\n" ++
  "local .shared .align 16 .b8 resp0[16];\n" ++
  "local .shared .align 16 .b8 resp1[16];\n" ++
  "local .shared .align 8 .b64 mbar0;\n" ++
  "local .shared .align 8 .b64 mbar1;\n" ++
  "local .shared .align 8 .b64 hand;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar0], 1;\n" ++
  "  mbarrier.init.shared::cta.b64 [hand], 1;\n" ++
  "  barrier.sync 0;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar0], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp0], [mbar0];\n" ++
  "  LW0:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar0], 0;\n" ++
  "  @!%p1 bra LW0;\n" ++
  "  LH:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p2, [hand], 0;\n" ++
  "  @!%p2 bra LH;\n" ++
  "  ld.shared.b128 %rq0, [resp0];\n" ++
  "  st.global.u32 [done], 1;\n" ++
  "thread 0 32\n" ++
  "  mbarrier.init.shared::cta.b64 [mbar1], 1;\n" ++
  "  barrier.sync 0;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mbar1], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp1], [mbar1];\n" ++
  "  LW1:\n" ++
  "  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mbar1], 0;\n" ++
  "  @!%p1 bra LW1;\n" ++
  "  mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [hand];\n" ++
  "final done = 1\n"

/-- (1) A second `try_cancel` in the same thread after reading a failed response faults (S:30378–30379). -/
theorem tc_again_same : summary tcAgainSame = some (["try_cancel"], true) := by native_decide

/-- (2) A second `try_cancel` in another thread of the CTA after a barrier faults (separates CTA scope from `po`). -/
theorem tc_again_peer_bar : summary tcAgainPeerBar = some (["try_cancel"], true) := by native_decide

/-- (3) Another thread of the CTA with no order between the second request and the failed response's read faults
(separates `¬BaseOrBefore i₂ rd` from the positive reading `BaseOrBefore rd i₂`). -/
theorem tc_again_unordered : summary tcAgainUnordered = some (["try_cancel"], true) := by native_decide

/-- (4) Waiting for the failed request's mbarrier completion without reading `[resp]` is clean (separates reading the
`WriteOnly` response bytes from observing completion alone). -/
theorem tc_wait_unread : summary tcWaitUnread = some ([], true) := by native_decide

/-- (5) Two requests in flight before either response is read are clean and admitted (separates `¬BaseOrBefore i₂ rd` from
`¬BaseOrBefore i₂ i₁` or forbidding two failed requests in one CTA). -/
theorem tc_two_in_flight : summary tcTwoInFlight = some ([], true) := by native_decide

set_option maxHeartbeats 20000000 in
/-- (6) Observing a succeeded response and then issuing another `try_cancel` is clean (separates `answer r₁ = some none`
from any observed response). -/
theorem tc_success_then_again : summary tcSuccessThenAgain = some ([], true) := by native_decide

/-- (7) Observing a failed response in CTA 0, synchronizing across the cluster, and issuing `try_cancel` in CTA 1 is
clean (separates `ctaOf` from `cluOf` and grid scope). -/
theorem tc_other_cta : summary tcOtherCta = some ([], true) := by native_decide

/-- (8) Another thread's `try_cancel` ordered before the failed response's read in `Before` alone (through its unit's
completion and a `.relaxed.cta` mbarrier arrival) is clean (separates `¬BaseOrBefore i₂ rd` from `¬BaseCause i₂ rd`,
`¬Cause i₂ rd` and `¬po i₂ rd`). -/
theorem tc_in_flight_before : summary tcInFlightBefore = some ([], true) := by native_decide

theorem tc_again_same_decoded : (testOf tcAgainSame).toOption.isSome = true := by native_decide

def tcAgainSameR : Test := (testOf tcAgainSame).toOption.get tc_again_same_decoded

theorem tc_again_same_found : ((Id.run (runOf false tcAgainSameR 400 64)).runs[0]?).isSome = true := by native_decide

def tcAgainSameRun : Found.Run Front.Reg :=
  (((Id.run (runOf false tcAgainSameR 400 64)).runs[0]?).get tc_again_same_found).2

/-- `Found.Run.prog` on `tcAgainSame`'s decoded instructions and the search's `Launch` layout, launch and `answer` is
proved `¬Safe` directly over the model's definitions by `Cert.not_safe _ .wrong` (`Tools/Cert.lean`,
`Exec.RetryCancel`). -/
theorem tc_again_same_not_safe : ¬(tcAgainSameRun.prog tcAgainSameR.R.d).Safe :=
  Cert.not_safe tcAgainSameRun.witness .wrong (by native_decide)

theorem q_fail_decoded : (testOf qFail).toOption.isSome = true := by native_decide

def qFailR : Test := (testOf qFail).toOption.get q_fail_decoded

theorem q_fail_found : (qFailR.sample "undefined").isSome = true := by native_decide

def qFailRun : Found.Run Front.Reg := ((qFailR.sample "undefined").get q_fail_found).2

/-- `Found.Run.prog` on `qFail`'s decoded instructions and the search's `Launch` layout, launch and `answer` is proved
`¬Safe` directly over the model's definitions by `Test.certified` (`Proofs/Kit/Walk.lean`, `Instr.clcQuery`,
S:30511–30512). -/
theorem q_fail_not_safe : ¬(qFailRun.prog qFailR.R.d).Safe :=
  (qFailR.certified ((qFailR.sample "undefined").get q_fail_found) (by native_decide)).not_safe

/-- CTA 1's first line is invalid. The issuer reads its fixed thread index before it attempts cancellation. -/
private def cancelledTrap : String :=
  (tcX.replace "thread 0 0\n" "thread 0 0\n  mov.u32 %r30, %tid.x;\n").replace
    "final ok = 1\n" "thread 1 0\n  trap;\nfinal ok = 1\n"

private def cancelledTrapCheck : Option Bool := do
  let T ← (testOf cancelledTrap).toOption
  let result := Id.run (searchOf T 398 64 (fun _ => false))
  let (_, run) ← result.runs.find? fun (claims, _) => claims.any fun | .outcome => true | _ => false
  let (_, active) ← result.runs.find? fun (claims, _) => claims.any fun | .stuck t => t == 1 | _ => false
  let P := run.prog T.R.d
  let w := run.witness
  let t : RTh run ← if h : 1 < run.La.envs.length then some ⟨1, h⟩ else none
  pure ((w.judge P).complete &&
    !{ w with steps := fun u => w.steps u ++ if u = t then [Cert.stop (P.env t) (P.env t).start] else [] }.failed P &&
    T.accepts active (.stuck 1))

/-- The run in which CTA 1 starts witnesses its invalid first line. The complete run whose request cancelled CTA 1 does
not: a cancelled CTA never starts (S:30336–30344), so its thread issues nothing (`Prog.Scheduled`), no failure either. -/
theorem cancelled_trap : cancelledTrapCheck = some true := by native_decide

#print axioms cancelled_trap

#print axioms tc_again_same_not_safe
#print axioms q_fail_not_safe
#print axioms tc_foreign
#print axioms tc_again_same
#print axioms tc_again_peer_bar
#print axioms tc_again_unordered
#print axioms tc_wait_unread
#print axioms tc_two_in_flight
#print axioms tc_success_then_again
#print axioms tc_other_cta
#print axioms tc_in_flight_before
#print axioms mc_own
#print axioms mc_peer
#print axioms mc_rank
#print axioms tc_success
#print axioms tc_fence
#print axioms tc_fence_response
#print axioms tc_nofence
#print axioms tc_all
#print axioms query
#print axioms tc_three
#print axioms tc_twice
#print axioms tc_claimed
#print axioms tc_wait_claim
#print axioms tc_claim_wait

/-! ## A response lands in a live CTA (`Exec.CancelIn`, S:30367–30368, D-CLCX) -/

/-- Two CTAs of one cluster past the cluster barrier: CTA 0 issues `try_cancel` (`.multicast::cluster::all` when `mc`)
and, when `wait`, waits for its own response before it exits, in a production kernel's form (`.acquire.cta` with a
suspend hint, as in CUTLASS's Blackwell GEMM, among the kernels studied); CTA 1 arms its own mbarrier and, under `mc`,
waits for its copy of the response, then stores `out`. When `close`, the two meet again at the cluster barrier before
they exit. -/
def tcExit (mc wait close : Bool) : String :=
  let all := if mc then ".multicast::cluster::all" else ""
  let bar := if close then "  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n" else ""
  "name tc-exit\nexpect allowed\ngrid 2\ncluster 2\nblock 1\n" ++
  "local .shared .align 16 .b8 resp[16];\nlocal .shared .align 8 .b64 mb;\ndecl .global .u32 out;\n" ++
  "thread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mb], 16;\n" ++
  "  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n" ++
  s!"  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes{all}.b128 [resp], [mb];\n" ++
  (if wait then "  mov.u32 %r1, 0;\n  W0:\n  mbarrier.try_wait.parity.shared.b64 %p0, [mb], %r1, 10000000;\n  @!%p0 bra W0;\n"
    else "") ++ bar ++
  "thread 1 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n" ++
  (if mc then "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mb], 16;\n" else "") ++
  "  barrier.cluster.arrive.release;\n  barrier.cluster.wait.acquire;\n" ++
  (if mc then "  W1:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra W1;\n" else "") ++
  "  st.global.u32 [out], 1;\n" ++ bar ++ "final out = 1\n"

set_option maxHeartbeats 80000000 in
/-- The issuer's own CTA may not exit while its response is in flight: exiting unwaited is a lifetime fault under
`::all` (where judging only the peer's copy, `Remote`, finds the program clean: CTA 1 waits for it) and under the plain
form (D-CLCX), while the issuer that waits for its response is clean in both forms. Each copy needs only its own CTA
alive (`Exec.CancelIn`): two CTAs each waiting for its own copy and exiting unsynchronized are clean, where the reading
"no CTA of the cluster exits before every copy lands" would make CTA 0's early exit undefined. -/
theorem tc_exit : summary (tcExit true false true) = some (["lifetime"], true) ∧
    summary (tcExit true true true) = some ([], true) ∧ summary (tcExit false false true) = some (["lifetime"], true) ∧
    summary (tcExit false true true) = some ([], true) ∧ summary (tcExit true true false) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- One thread, its operands good, sends a commit's arrival, or a bulk copy with its signal, to the CTAs that `mask` names. -/
def toMask (copy : Bool) (mask : Nat) : String :=
  "name to-mask\nexpect allowed\ndecl .global .align 16 .b8 src[16];\nlocal .shared .align 16 .b8 dst[16];\n" ++
  "local .shared .align 8 .b64 mb;\nlocal .reg .b16 mask;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n" ++
  s!"  mov.b16 mask, {mask};\n  mov.b32 %r0, mb;\n" ++
  if copy then "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], 16;\n" ++
    "  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [dst], [src], 16, [%r0], mask;\n"
  else "  tcgen05.fence::after_thread_sync;\n  tcgen05.fence::before_thread_sync;\n" ++
    "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%r0], mask;\n"

/-- **A mask that names no CTA leaves no step** (`Env.dests`), even where every operand is good; one that names the thread's
own does. Wrong reading separated: such an instruction does nothing, which PTX does not say (S:21290–21297,
S:45150–45156). -/
theorem no_destination : [(false, 0), (false, 1), (true, 0), (true, 1)].map (fun (c, m) => summary (toMask c m)) =
    [some (["undefined"], true), some ([], true), some (["undefined"], true), some ([], true)] := by native_decide

#print axioms tc_exit
#print axioms no_destination

end Lachesis.Clc
