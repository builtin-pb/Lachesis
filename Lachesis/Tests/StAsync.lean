import Tools.Runner

/-!
# `st.async` and the restricted acquire decided on programs

`st.async` (S:18546–18658; `Instr.stAsync`, `AsyncOp.elem`) issues weak stores into the shared memory of a CTA of its
cluster, in no program order, then a complete-tx of their bytes on that CTA's mbarrier, which the model reads as a
release at cluster scope (D-CR, at `Exec.rel`; PTX gives it no semantics, S:18602–18607). The production kernels
(FlashInfer's cluster softmax, CuTe-DSL's GQA decode) wait with a `.relaxed.cluster` retry loop, then
`fence.acquire.sync_restrict::shared::cluster.cluster`, whose class filters what a synchronization with it carries
(D-RACQ, at `Exec.RestrictedSync`). Each rule is decided on a program on each side, the litmus files T1680's rows (B300)
stand behind:

* **The complete-tx releases the stores** (D-CR): read after the kernels' wait and restricted acquire, the word is the
  peer's (`restricted_acquire_clean`), as after the default `.cta` acquiring wait (`cta_wait_clean`, T1477) and in the
  kernels' `.v4.b32` form, the last word the last lane's (`vector_clean`); after the relaxed loop alone the load races
  (`relaxed_alone_races`). Into the issuer's own CTA (S:18621–18622) the stores are weak (S:18617): its own relaxed
  overwrite after its wait races with them (`own_cta_alone_races`) unless the restricted acquire precedes it
  (`own_cta_clean`).
* **It carries none of its issuer's earlier work** (S:7240–7244): the issuer's earlier weak global store races with the
  reader's load after an `.acquire.cluster` wait (`global_store_races`, T1680 HW+), and so does its own shared store
  read across the cluster after the restricted acquire (`own_store_races`), unless a restricted release precedes the
  `st.async` (`restricted_release_clean`: its class holds the store, S:7162–7165, S:27046–27051).
* **The restricted acquire's class** (D-RACQ): a global store before the release is not acquired
  (`Tests/SyncRestrict.lean`'s `acquire_alone_stale`, T836); a shared one is, from any release: the complete-tx (above),
  a plain release (`plain_release_clean`), and a release store itself, read through a later store of its release
  sequence (`release_itself_clean`; a relaxed store in its place races, `relaxed_itself_races`). What a first restricted
  acquire took, a second does not (D-RREL's reach;
  `litmus/fences/two-restricted-acquires-relay-shared-store-not-overwritten`).
* **Its conditions** (S:18619–18626): a cluster of one CTA is undefined (`one_cta`); destination and mbarrier in two
  CTAs, `litmus/async/st-async-weak-shared-cluster-mismatched-dst-and-mbar-ctas-bad`.

The programs are decided as `RedAsync.lean`'s are (`Runner.summary`: the faults found, and whether the outcome is
admitted). A forbidden outcome and a missing fault mean none found by the bounded search.
-/

namespace Lachesis.StAsync

open Lachesis.Runner

def restrictedAcquire : String :=
  include_str "../../litmus/async/peer-st-async-relaxed-cluster-wait-restricted-acquire-ld-reads-word.litmus"
def ctaWait : String := include_str "../../litmus/async/peer-st-async-cta-wait-ld-reads-word.litmus"
def relaxedAlone : String := include_str "../../litmus/async/peer-st-async-relaxed-cluster-wait-alone-ld-races.litmus"
def globalStore : String :=
  include_str "../../litmus/async/peer-st-async-after-weak-global-store-acquire-cluster-wait-reads-it-stale.litmus"
def ownStore : String :=
  include_str "../../litmus/async/peer-st-async-after-own-shared-store-no-fence-restricted-acquire-read-races.litmus"
def restrictedRelease : String :=
  include_str "../../litmus/async/peer-st-async-after-restricted-release-own-shared-store-restricted-acquire-reads-it.litmus"
def oneCta : String := include_str "../../litmus/async/st-async-weak-one-cta-cluster-bad.litmus"

/-- `restrictedAcquire` in the kernels' vector form: four words in one `st.async.….v4.b32`, the last one read, neither
its old value nor the first lane's. -/
def vector : String :=
  "name st.async.v4.b32 of 7, 9, 11, 13 into a peer CTA's words, each 7 before, the kernels' wait and restricted " ++
  "acquire, then ld.shared of the last word\n" ++
  "expect forbidden\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "decl .global .u32 out;\n" ++
  "local .shared .align 8 .b64 bar;\n" ++
  "local .shared .align 16 .b32 w[4];\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r5, bar;\n" ++
  "  mapa.shared::cluster.u32 %r6, %r5, 1;\n" ++
  "  mov.u32 %r7, w;\n" ++
  "  mapa.shared::cluster.u32 %r8, %r7, 1;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "  mov.u32 %r9, 7;\n" ++
  "  mov.u32 %r10, 9;\n" ++
  "  mov.u32 %r11, 11;\n" ++
  "  mov.u32 %r12, 13;\n" ++
  "  st.async.shared::cluster.mbarrier::complete_tx::bytes.v4.b32 [%r8], {%r9, %r10, %r11, %r12}, [%r6];\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "thread 1 0\n" ++
  "  mov.u32 %r0, 7;\n" ++
  "  st.shared.v4.u32 [w], {%r0, %r0, %r0, %r0};\n" ++
  "  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n" ++
  "  fence.mbarrier_init.release.cluster;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "  {\n" ++
  "    .reg .pred P1;\n" ++
  "    WAIT:\n" ++
  "    mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 P1, [bar], 0, 10000000;\n" ++
  "    @P1 bra.uni DONE;\n" ++
  "    bra.uni WAIT;\n" ++
  "    DONE:\n" ++
  "  }\n" ++
  "  fence.acquire.sync_restrict::shared::cluster.cluster;\n" ++
  "  ld.shared.u32 %r1, [w+12];\n" ++
  "  st.global.u32 [out], %r1;\n" ++
  "  barrier.cluster.arrive;\n" ++
  "  barrier.cluster.wait;\n" ++
  "final out = 7\n"

/-- An `st.async` into the issuer's own CTA, its wait, and its own relaxed overwrite, after the restricted acquire
(`withAcquire`) or not. -/
def ownCta (withAcquire : Bool) : String :=
  "name st.async into the issuer's own CTA, its relaxed wait" ++
  (if withAcquire then ", the restricted acquire" else "") ++
  ", then its relaxed overwrite\n" ++
  "expect forbidden\n" ++
  "grid 2\n" ++
  "cluster 2\n" ++
  "local .shared .align 8 .b64 M;\n" ++
  "local .shared .align 4 .b32 x;\n" ++
  "thread 0 0\n" ++
  "  mbarrier.init.shared::cta.b64 [M], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [M], 4;\n" ++
  "  mov.u32 %r0, x;\n" ++
  "  st.async.weak.shared::cluster.mbarrier::complete_tx::bytes.u32 [%r0], 7, [M];\n" ++
  "  W:\n" ++
  "  mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 %p1, [M], 0;\n" ++
  "  @!%p1 bra W;\n" ++
  (if withAcquire then "  fence.acquire.sync_restrict::shared::cluster.cluster;\n" else "") ++
  "  st.relaxed.cta.shared.u32 [x], 9;\n" ++
  "final x = 7\n"

/-- A shared store, a plain release, a relaxed spin, the restricted acquire, and an overwrite. -/
def plainRelease : String :=
  "name a shared store, st.release.global, a relaxed spin and the restricted acquire, then an overwrite\n" ++
  "expect forbidden\n" ++
  "block 2\n" ++
  "decl .global .u32 f;\n" ++
  "local .shared .u32 x;\n" ++
  "thread 0 0\n" ++
  "  st.shared.u32 [x], 1;\n" ++
  "  st.release.cta.global.u32 [f], 1;\n" ++
  "thread 0 1\n" ++
  "  L:\n" ++
  "  ld.relaxed.cta.global.u32 %r0, [f];\n" ++
  "  setp.eq.u32 %p0, %r0, 0;\n" ++
  "  @%p0 bra L;\n" ++
  "  fence.acquire.sync_restrict::shared::cluster.cluster;\n" ++
  "  st.shared.u32 [x], 2;\n" ++
  "final x = 1\n"

/-- A shared store of 0, `.release` or `.relaxed` (`sem`), then a relaxed 2, read by a spin, the restricted acquire, and
an overwrite of the word. -/
def itself (sem : String) : String :=
  "name st." ++ sem ++ ".shared of 0, then a relaxed 2, read by a relaxed spin, the restricted acquire, then an " ++
  "overwrite\n" ++
  "expect allowed\n" ++
  "block 64\n" ++
  "local .shared .u32 x;\n" ++
  "thread 0 0\n" ++
  "  st.shared.u32 [x], 0;\n" ++
  "  barrier.sync 0;\n" ++
  "  st." ++ sem ++ ".cta.shared.u32 [x], 0;\n" ++
  "  st.relaxed.cta.shared.u32 [x], 2;\n" ++
  "thread 0 32\n" ++
  "  barrier.sync 0;\n" ++
  "  L:\n" ++
  "  ld.relaxed.cta.shared.u32 %r0, [x];\n" ++
  "  setp.eq.u32 %p0, %r0, 0;\n" ++
  "  @%p0 bra L;\n" ++
  "  fence.acquire.sync_restrict::shared::cluster.cluster;\n" ++
  "  st.shared.u32 [x], 3;\n" ++
  "final x = 3\n"

theorem restricted_acquire_clean : summary restrictedAcquire = some ([], false) := by native_decide
theorem cta_wait_clean : summary ctaWait = some ([], false) := by native_decide
theorem vector_clean : summary vector = some ([], false) := by native_decide
theorem relaxed_alone_races : summary relaxedAlone = some (["race"], true) := by native_decide
theorem global_store_races : summary globalStore = some (["race"], true) := by native_decide
theorem own_store_races : summary ownStore = some (["race"], true) := by native_decide
theorem restricted_release_clean : summary restrictedRelease = some ([], false) := by native_decide
theorem one_cta : summary oneCta = some (["undefined"], true) := by native_decide
theorem own_cta_clean : summary (ownCta true) = some ([], false) := by native_decide
theorem own_cta_alone_races : summary (ownCta false) = some (["race"], true) := by native_decide
theorem plain_release_clean : summary plainRelease = some ([], false) := by native_decide
theorem release_itself_clean : summary (itself "release") = some ([], true) := by native_decide
theorem relaxed_itself_races : summary (itself "relaxed") = some (["race"], true) := by native_decide

#print axioms restricted_acquire_clean
#print axioms cta_wait_clean
#print axioms vector_clean
#print axioms relaxed_alone_races
#print axioms global_store_races
#print axioms own_store_races
#print axioms restricted_release_clean
#print axioms one_cta
#print axioms own_cta_clean
#print axioms own_cta_alone_races
#print axioms plain_release_clean
#print axioms release_itself_clean
#print axioms relaxed_itself_races

end Lachesis.StAsync
