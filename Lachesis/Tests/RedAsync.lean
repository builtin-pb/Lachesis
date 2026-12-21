import Tools.Runner

/-!
# `red.async` decided on the thread step and the checker on events

`red.async` (S:28044–28212; `Instr.redAsync`, `AsyncOp.elem`) issues an asynchronous reduction: a unit's `Op.rmw` in no
program order (S:7229–7231), and in the mbarrier form a complete-tx of its bytes (`Access.signal`). Each rule is
decided on a program on each side:

* **The reduction is in no program order** (S:7229–7231, S:28100–28102): the issuer's own later load may read the word
  before the add (`own_load_old`), and its own later weak store races with the reduction (`weak_store_races`); `red`
  is in program order (`red_own_load`, `red_weak_store`).
* **A release `red.async` heads a release pattern on its own write, after the issuer's earlier accesses**
  (`Exec.BaseEdge`'s issue arm, S:7167–7170): an acquire poll that reads the add orders a data load after the
  issuer's data store (`mp_acquire`); a volatile poll heads no acquire pattern, and the data load races
  (`mp_volatile`). The edge ends at that write: a later release by the issuer does not carry the add (`later_release`).
* **A complete-tx carries none of its issuer's earlier work** (S:7162–7165 only through a fence): after a wait on the
  peer's mbarrier, a load races with the issuer's earlier global store (`earlier_store`), unless a release fence
  precedes the issue and the wait acquires at a scope covering the fence (`fence_earlier_store`).
* **The complete-tx releases the reduction at cluster scope** (S:28154–28157, `Exec.CarriedBy`): after the default
  `.cta` acquiring wait an atom reads the add (`cta_wait_sum`, T1477); before the wait it may not
  (`atom_before_wait`).
* **The release form's window** (S:28190–28192): a generic address in the shared window is undefined
  (`generic_shared`); one in the global window adds (`generic_global`).
* **The mbarrier form's CTAs** (S:28160–28167): word and mbarrier in the issuer's own CTA (`own_cta`), or in two CTAs
  (`split_cta`), are undefined; both in one peer CTA is defined (`cta_wait_sum`).
* **An issued reduction is performed** (`Exec.HangAt`): a peer spinning for the add leaves its loop after the issuer
  ends (`issuer_ends`), and hangs spinning for a value no add gives (`spins_for_two`).

The programs are decided as `Pat.lean`'s are (`Runner.summary`); the strings are the litmus files' texts, or a named
file's twin. A forbidden outcome and a missing fault mean none found by the bounded search.
-/

namespace Lachesis.RedAsync

open Lachesis.Runner

/-- `litmus/memory/red-async-release-own-load-old.litmus`. -/
def ownLoadOld : String :=
  "name A thread's release red.async, then its own relaxed load of the word: the load may read the value before the add, as the reduction is asynchronous and in no program order\nrecords PTX S:28100-28104 (red.async initiates an asynchronous reduction), S:7226-7231 (asynchronous operations are ordered after prior instructions, not part of the program order), S:7406-7407 (coherence) (no record)\nstatus PTX\nnote The reduction is its unit's read-modify-write (Instr.redAsync), ordered after the thread's earlier instructions but before none of its later ones, so the relaxed load may read x's initial 0. Its synchronous twin (red.release, Lachesis/Tests/RedAsync.lean) forbids it: a read after its own thread's write in program order reads it or a later write. PTX's text permits the outcome; no hardware record runs it (hardware question H2 of red-design.md), so unseen.\nexpect unseen\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  red.async.release.gpu.global.add.u32 [x], 1;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  st.global.u32 [out], %r1;\nfinal out = 0\n"

/-- `ownLoadOld` with `red.release`, which is in program order. -/
def redOwnLoad : String :=
  "name A thread's red.release, then its own relaxed load of the word: the load reads the add, as red is in program order\nexpect forbidden\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  red.release.gpu.global.add.u32 [x], 1;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  st.global.u32 [out], %r1;\nfinal out = 0\n"

/-- `litmus/memory/red-async-release-then-weak-store-races.litmus`. -/
def weakStore : String :=
  "name A thread's release red.async, then its own weak store to the word, race: the reduction is not in the thread's program order, so the two are not morally strong and nothing orders them\nrecords PTX S:28100-28104 (asynchronous reduction), S:7226-7231 (not part of the program order), S:7099-7106 (morally strong: related in program order, or both strong), S:7116-7119 (data race) (no record)\nstatus PTX\nnote The weak store and the strong reduction overlap, one writes, they are not morally strong (the reduction is in no program order, and the store is weak), and causality orders neither before the other: the reduction precedes none of its thread's later instructions. The outcome x = 6, the reduction landing after the store, is a run the asynchronous reading admits. The synchronous twin (red.release, Lachesis/Tests/RedAsync.lean) is clean and leaves x = 5.\nexpect bad\nprogram bad\ndecl .global .u32 x;\nthread 0 0\n  red.async.release.gpu.global.add.u32 [x], 1;\n  st.global.u32 [x], 5;\nfinal x = 6\n"

/-- `weakStore` with `red.release`, which is in program order. -/
def redWeakStore : String :=
  "name A thread's red.release, then its own weak store to the word: ordered by program order, no race, the store last\nexpect forbidden\nprogram clean\ndecl .global .u32 x;\nthread 0 0\n  red.release.gpu.global.add.u32 [x], 1;\n  st.global.u32 [x], 5;\nfinal x = 6\n"

/-- `litmus/fences/red-async-release-mp.litmus`. -/
def mpAcquire : String :=
  "name Message passing through a release red.async: a reader in another CTA whose acquire poll reads the add reads the issuer's earlier data store\nrecords PTX S:7143-7145 (a release pattern makes prior operations of the current thread visible), S:7167-7170 (a release asynchronous operation that performs a strong write on M is a release pattern), S:7229-7230 (asynchronous operations are ordered after prior instructions), S:28181-28184 (red.async.release: a strong operation with release semantics at its scope) (no record)\nstatus PTX\nnote The reduction heads its own release pattern; the issuer's store precedes the issue, the issue its reduction (Exec.BaseEdge's issue arm, release writes only), and the reduction synchronizes with the acquire poll that reads it, so the data load reads 1 and the program has no race. Reading the release as carrying nothing of its issuer's (tx-verify's) makes the store and load race.\nexpect forbidden\nprogram clean\ngrid 2\ndecl .global .u32 d;\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  st.global.u32 [d], 1;\n  red.async.release.gpu.global.add.u32 [f], 1;\nthread 1 0\n  LF:\n  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  ld.global.u32 %r2, [d];\n  st.global.u32 [out], %r2;\nfinal out = 0\n"

/-- `litmus/fences/red-async-release-mp-volatile-poll-races.litmus`. -/
def mpVolatile : String :=
  "name Message passing through a release red.async to a volatile poll, the FlashInfer MNNVL kernels' counter poll: the poll does not acquire, so the issuer's earlier data store races with the reader's data load\nrecords PTX S:7167-7170 (the release pattern), S:7172-7202 (acquire patterns: ld.volatile is .relaxed.sys, S:6983-6985, no acquire), S:7265-7280 (synchronization needs an acquire pattern), S:7116-7119 (data race) (no record)\nstatus PTX\nnote As red-async-release-mp, with the reader's poll the kernels' ld.volatile.global (fi-mnnvl-rmsnorm-lamport.ptx:557, fi-mnnvl-allreduce-rmsnorm-oneshot.ptx:4719): a relaxed read heads no acquire pattern, so the reduction synchronizes with nothing and nothing orders the weak store before the weak load.\nexpect bad\nprogram bad\ngrid 2\ndecl .global .u32 d;\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  st.global.u32 [d], 1;\n  red.async.release.gpu.global.add.u32 [f], 1;\nthread 1 0\n  LF:\n  ld.volatile.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  ld.global.u32 %r2, [d];\n  st.global.u32 [out], %r2;\nfinal out = 0\n"

/-- `litmus/fences/red-async-release-later-release-relay.litmus`. -/
def laterRelease : String :=
  "name A release red.async, then a release store of a flag in the same thread: a reader acquiring the flag may read the word before the add, as the reduction precedes none of its thread's later instructions\nrecords PTX S:28100-28104 (asynchronous reduction), S:7226-7231 (asynchronous operations are not part of the program order), S:7143-7145 (a release pattern makes prior operations of the current thread visible) (no record)\nstatus PTX\nnote The flag's release pattern carries the thread's earlier instructions, the reduction's issue among them, but not the reduction, which no later instruction of the thread follows; the reader's relaxed load of x may read 0. Reading red.async as its thread's own red.release forbids it. PTX's text permits it; no hardware record runs it (red-design.md, H2), so unseen.\nexpect unseen\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  red.async.release.gpu.global.add.u32 [x], 1;\n  st.release.gpu.global.u32 [f], 1;\nthread 1 0\n  LF:\n  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  ld.relaxed.gpu.global.u32 %r2, [x];\n  st.global.u32 [out], %r2;\nfinal out = 0\n"

/-- `litmus/async/peer-red-async-issuer-earlier-store-stale.litmus`. -/
def earlierStore : String :=
  "name A peer's red.async completing on this CTA's barrier does not carry the issuer's earlier global store: after the wait, a load may read the old value\nrecords PTX S:28152-28157 (a relaxed reduction; the complete-tx releases at cluster scope), S:7240-7244 (a bulk copy's complete-tx does not transitively order the issuer's prior instructions), S:7167-7170 (no record; T1476's neg rows show the issuer's earlier stores missed after bulk copies' completions, HW+, not red.async)\nstatus PTX\nnote Rank 0 stores d after the cluster barrier, then adds 1 to rank 1's word with red.async completing on rank 1's barrier; rank 1 waits with the default (.acquire.cta) loop and loads d. The model carries only the unit's own reduction to the waiter (Exec.CarriedBy), not the issuer's store (Exec.BaseEdge's issue arm reaches release writes only, never a signal), so the load may read 0 and races with the store. PTX's text is two-way: S:7240-7244 names cp.async.bulk and cp.reduce.async.bulk only, while S:7167-7170's pattern could be read onto the release complete-tx. No record runs red.async so, hence unseen.\nexpect unseen\ngrid 2\ncluster 2\ndecl .global .u32 d;\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  st.global.u32 [d], 1;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  st.shared.u32 [w], 5;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 4;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.global.u32 %r1, [d];\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nfinal out = 0\n"

/-- `earlierStore` with `fence.acq_rel.cluster` before the issue (S:7162–7165) and the wait acquiring at `.cluster`,
whose scope covers the fence. -/
def fenceEarlierStore : String :=
  "name A release fence before a peer red.async heads a release pattern on its complete-tx: after a cluster-scope acquiring wait, the load reads the issuer's earlier store\nexpect forbidden\nprogram clean\ngrid 2\ncluster 2\ndecl .global .u32 d;\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  st.global.u32 [d], 1;\n  fence.acq_rel.cluster;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  st.shared.u32 [w], 5;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 4;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.global.u32 %r1, [d];\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nfinal out = 0\n"

/-- `litmus/async/peer-red-async-cta-wait-atom-reads-sum.litmus`. -/
def ctaWaitSum : String :=
  "name A peer CTA's red.async add into this CTA's word, completing on this CTA's barrier: the default .cta wait, then atom.relaxed.cta of the word, never reads the value before the add\nrecords T1477 (hardware/tests/peer-engine-cta-wait/st-red.cu, rows OP=red R=atom mode=q); hardware/b300-2026-12-09/T1477/README.md\nstatus HW0 cal. · B\nnote Record: rows OP=red W=def R=atom read 0 stale of 79,920,000 buffers (1, 32 and 1,024 words, three floods, ptxas 12.9, 13.0-13.3 and the JIT), and every red.async row of the second pass (the hinted wait, 4- to 16-CTA clusters) 0 of 492,480,000; the rows' own calibrations fired in the same processes, after the writes only under network contention (T1477 README, Result).\nnote Rank 0 adds 1 to rank 1's word with red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32, completing on rank 1's barrier; rank 1 waits with the default mbarrier.try_wait.parity (.acquire.cta) loop and reads the word with atom.relaxed.cta.shared::cta.add.u32 of 0. Outcome: the atom returns the old 5, not 6.\nnote Simplifications: one word for the record's 1, 32 and 1,024 (added by the issuer warp's lanes, last first); one trial for the record's loop with its free-barrier handback; the old value is rank 1's store here, the running sum of earlier trials in the record; the flood warps are dropped.\nnote PTX: red.async's reduce is relaxed at the instruction's scope and its complete-tx has .release semantics at .cluster scope (S:28152-28157); the default wait is .acquire at .cta scope (S:29944-29951); a release and an acquire are morally strong only if each one's scope includes the other's thread (S:7101-7103), and S:20688-20691 (a complete phase lets all participating threads access the results) is stated for the completion mechanisms of asynchronous copy operations (S:20642-20653), a section red.async (9.7.15.7) is outside. Never observed, calibrations firing in the same processes: unseen.\nexpect unseen\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  mov.u32 %r0, 5;\n  st.shared.u32 [w], %r0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 4;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  atom.relaxed.cta.shared::cta.add.u32 %r1, [w], 0;\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nfinal out = 5\nvalues 6\n"

/-- `ctaWaitSum` with the atom before the wait. -/
def atomBeforeWait : String :=
  "name Before the wait for a peer red.async's complete-tx, an atom of the word may read it before the add\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  mov.u32 %r0, 5;\n  st.shared.u32 [w], %r0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 4;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  atom.relaxed.cta.shared::cta.add.u32 %r1, [w], 0;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nfinal out = 5\n"

/-- `litmus/operands/red-async-release-generic-shared-undefined.litmus`. -/
def genericShared : String :=
  "name A release red.async whose generic address falls in the shared window is undefined\nrecords PTX S:28190-28192 (without .ss, a generic address outside the .global window is undefined) (no record)\nstatus PTX\nnote The release form reads its address in the global window (Instr.redAsync), where a shared variable's generic address names no byte, so the instruction has no step. Its twin with the generic address of a global variable (Lachesis/Tests/RedAsync.lean) is defined and clean.\nexpect bad\nprogram bad\nlocal .shared .align 4 .u32 w;\nthread 0 0\n  cvta.shared.u64 %rd1, w;\n  red.async.release.gpu.add.u32 [%rd1], 1;\n"

/-- `genericShared` with a generic address in the global window. -/
def genericGlobal : String :=
  "name A release red.async whose generic address falls in the global window performs its add\nexpect allowed\nprogram clean\ndecl .global .u32 x;\nthread 0 0\n  cvta.global.u64 %rd1, x;\n  red.async.release.gpu.add.u32 [%rd1], 1;\nfinal x = 1\n"

/-- `litmus/async/red-async-own-cta-undefined.litmus`. -/
def ownCta : String :=
  "name A red.async into the executing CTA's own shared memory, completing on its own barrier, is undefined\nrecords PTX S:28158-28167 (the destination and the mbarrier must belong to one CTA other than the executing thread's, within the cluster; otherwise undefined) (no record)\nstatus PTX\nnote Both addresses are rank 0's, the issuer's own CTA, so the instruction has no step (Instr.redAsync's guard).\nexpect bad\nprogram bad\ngrid 2\ncluster 2\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 0;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n"

/-- `litmus/async/red-async-split-cta-undefined.litmus`. -/
def splitCta : String :=
  "name A red.async whose destination and mbarrier lie in different CTAs of the cluster is undefined\nrecords PTX S:28158-28167 (the destination and the mbarrier must belong to the same CTA; otherwise undefined) (no record)\nstatus PTX\nnote The destination is rank 1's word, the mbarrier rank 0's (the issuer's own), so the instruction has no step (Instr.redAsync's guard).\nexpect bad\nprogram bad\ngrid 2\ncluster 2\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 4 .b32 w;\nthread 0 0\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 0;\n  mov.u32 %r7, w;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%r8], 1, [%r6];\n"

/-- A peer spins for a release `red.async`'s add after its issuer ends. -/
def issuerEnds : String :=
  "name The issuer of a release red.async ends while a peer spins for the add: the add is performed, the peer leaves its loop\nexpect allowed\nprogram clean\ngrid 2\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  red.async.release.gpu.global.add.u32 [f], 1;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LP;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

/-- `issuerEnds` spinning for 2, which no add gives. -/
def spinsForTwo : String :=
  "name The issuer of a release red.async ends while a peer spins for a value no add gives: the peer hangs\nexpect bad\nprogram bad\ngrid 2\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  red.async.release.gpu.global.add.u32 [f], 1;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 2;\n  @%p1 bra LP;\n  st.global.u32 [out], %r1;\nfinal out = 2\n"

theorem own_load_old : summary ownLoadOld = some ([], true) := by native_decide
theorem red_own_load : summary redOwnLoad = some ([], false) := by native_decide
theorem weak_store_races : summary weakStore = some (["race"], true) := by native_decide
theorem red_weak_store : summary redWeakStore = some ([], false) := by native_decide
theorem mp_acquire : summary mpAcquire = some ([], false) := by native_decide
theorem mp_volatile : summary mpVolatile = some (["race"], true) := by native_decide
theorem later_release : summary laterRelease = some ([], true) := by native_decide
theorem earlier_store : summary earlierStore = some (["race"], true) := by native_decide
theorem fence_earlier_store : summary fenceEarlierStore = some ([], false) := by native_decide
theorem cta_wait_sum : summary ctaWaitSum = some ([], false) := by native_decide
theorem atom_before_wait : summary atomBeforeWait = some ([], true) := by native_decide
theorem generic_shared : summary genericShared = some (["undefined"], true) := by native_decide
theorem generic_global : summary genericGlobal = some ([], true) := by native_decide
theorem own_cta : summary ownCta = some (["undefined"], true) := by native_decide
theorem split_cta : summary splitCta = some (["undefined"], true) := by native_decide
theorem issuer_ends : summary issuerEnds = some ([], true) := by native_decide
theorem spins_for_two : summary spinsForTwo = some (["hang"], false) := by native_decide

#print axioms own_load_old
#print axioms red_own_load
#print axioms weak_store_races
#print axioms red_weak_store
#print axioms mp_acquire
#print axioms mp_volatile
#print axioms later_release
#print axioms earlier_store
#print axioms fence_earlier_store
#print axioms cta_wait_sum
#print axioms atom_before_wait
#print axioms generic_shared
#print axioms generic_global
#print axioms own_cta
#print axioms split_cta
#print axioms issuer_ends
#print axioms spins_for_two

end Lachesis.RedAsync
