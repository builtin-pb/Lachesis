import Proofs.Kit.Sync
import Proofs.Kit.LemLast

/-!
# Kernel proofs: a Tensor Memory result handed over through `tcgen05.commit` 

The fifth pattern: one thread issues a `tcgen05.mma` and a `tcgen05.commit` arriving on an mbarrier; another waits for
the mbarrier's phase, passes `tcgen05.fence::after_thread_sync` and reads D with `tcgen05.ld` (S:45128–45135: the commit
makes the mbarrier track the completion of the thread's prior asynchronous `tcgen05` operations; S:41255–41265: the
after-fence orders the `tcgen05` instructions after it after what the thread synchronized with). Each lemma is over any
execution and names no kernel:

* `commit_reports`: the commit's arrive-on reports every access of an MMA (or `tcgen05.cp`) its thread issued before it
  (`CompletedBy`, `TrackedByArm`'s committed arm): the edge from the multiply's write to the signal.
* `ld_reports`: a `tcgen05.wait::ld`'s completion reports every `tcgen05.ld` access its thread issued before it
  (`TrackedByArm`'s `.asyncWait .tcLd` arm): the edge from a lane's read of a cell to what follows the wait, such as the free.
* `exit_cause`: an access with an exit `s` (a completion reporting it) is caused before every access of an operation
  whose issue `s` reaches in base causality, both of one proxy, generic or performed in one CTA (`ProxyPreserved`'s
  first arm); that they differ is the caller's.
* `rep_after_fence`: an access a signal reports (the multiply's write) is caused before the access of any operation
  issued after an after-fence after a wait the signal synchronizes with (the `tcgen05.ld`): program order passes from
  the wait to the after-fence and from it to any issue (`CausalPo`, D-ORD), which a wait alone would not pass to an
  asynchronous issue. Where both ends are Tensor Memory accesses they are generic (`proxy_tmem`):
  no proxy fence is needed. Where both are shared-memory accesses of asynchronous-proxy units in one CTA (`proxy_async`:
  a bulk copy's write and a `tcgen05.mma`'s read through its descriptors, S:41415–41416) they are ordered too, the
  waiting CTA's own asynchronous reads of what the phase completed (`Exec.ctaOf`, S:7350–7351, S:20688–20691): the tensor
  copy's tile before the MMA that reads it, with no `fence.proxy.async`.
* `mb_rep_after_fence`: `rep_after_fence` with the synchronization read off the mbarrier's writes
  (`LemSync.mb_obs_all`, a first-phase wait that returned): what a kernel proof states of its words.
* `rf_between`: a read of a byte caused after a write of it, every other non-initial write of the byte caused before
  that write or after the read, reads the byte from that write. For an allocation's cell: the grant before the
  multiply's write and the free after the load, so the load returns what the multiply wrote.

How tx-verify and TensorLean state the hand-off: tx-verify models Tensor Memory and the MMA's completion (`Core/Tmem/`,
`Core/Tc/`) and takes two orders as assumptions a kernel declares at named sites, a commit's arrive-on before the
thread's next commit's (`Assumption/CommitOrder.lean`) and a `tcgen05.ld` complete once its registers are used
(`Assumption/TcLdDataflow.lean`); TensorLean keeps the MMA and the commit in flight as asynchronous operations
(`AsyncOp.tcMma`; `AsyncOp.tcCommit`, an arrive-on once the thread's earlier MMAs are performed; `AsyncOp.ready`), so
the hand-off is the order in which its asynchronous agent performs them. Here the multiply is a unit (an issue and its
accesses), the commit's signal its completion (`CompletedBy`), and the edge is causality's own `CarriedBy` step: each lemma holds
of any admitted execution, with no assumption.

Kernel lines of the shape (MMA, commit, a wait in another warp, after-fence, `tcgen05.ld`): `K:fa4-1cta:832`–`:847`
(after-fence, eight MMAs, the commit); among the kernels studied, a toy `tcgen05` MMA kernel and CUTLASS's SM100
stream-K GEMM have it too.
-/

namespace Lachesis.Exec

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type} {G : Exec I E}

/-- A Tensor Memory access that reads no map is generic: the asynchronous proxy is an asynchronous operation's access
with no Tensor Memory byte, the tensormap proxy a map read's (`proxy`, S:7055–7057, S:41415–41416). -/
theorem proxy_tmem {x : E} {l : I.Loc} (hl : l ∈ G.fp x) (hs : G.space l = .tmem)
    (hm : ∀ a ok, G.operand? x ≠ some (.map a ok)) : G.proxy x = .generic := by
  unfold Exec.proxy
  split
  · next i a hev =>
    have hla : l ∈ a.fp := by simpa [Exec.fp, hev] using hl
    simp only [Exec.operand?, Exec.acc?, hev, Option.bind_some] at hm
    rw [ite_eq_right (by rcases h : a.op.operand? with _ | (_ | _ | _ | ⟨b, ok⟩) <;> simp_all), ite_eq_right_iff]
    simp only [Bool.and_eq_true, List.all_eq_true]
    rintro ⟨-, h⟩
    simpa [hs] using h l hla
  · rfl

/-- An access of an asynchronous-proxy operation's unit (a bulk copy's, a `tcgen05.mma`'s), no object update and no
map read, with no Tensor Memory byte, is asynchronous (`proxy`, S:7056–7066, S:41415–41416). -/
theorem proxy_async {x i : E} {a : Access I.Loc E .unit} {c : AsyncOp} (hx : G.ev x = .unit i a) (ho : a.op.obj = false)
    (hi : G.asyncOp i = some c) (hc : c.asyncProxy = true) (hl : ∀ l ∈ a.fp, G.space l ≠ .tmem)
    (hm : ∀ b ok, a.op.operand? ≠ some (.map b ok) := by simp [Op.operand?]) : G.proxy x = .async := by
  rcases h : a.op.operand? with _ | (_ | _ | _ | ⟨b, ok⟩) <;> simp_all [Exec.proxy, List.all_eq_true]

/-- **A commit reports its thread's earlier MMAs.** The arrive-on of a `tcgen05.commit` issued at `i` reports each
access of an operation issued at `j` before it whose issue is committed (an MMA, a `tcgen05.cp`: S:45128–45135). -/
theorem commit_reports {x j i s : E} {c : AsyncOp} {fp : List I.Loc} {st : Strength (Rd × Wr)} {v : Val}
    (hx : G.Issued x j c) (hacc : G.obj x = false) (hc : c.committed = true) (hpo : G.po j i)
    (hi : G.asyncOp i = some .commit) (hs : G.ev s = .unit i ⟨fp, .rmw st (.mb 1 0) none v⟩) : G.CompletedBy x s :=
  ⟨hacc, .inr ⟨j, c, hx, by simp [TrackedByArm, hs, hpo, hi, hc]⟩⟩

/-- **A `tcgen05.wait::ld` reports its thread's earlier loads.** The completion `s` of a `tcgen05.wait::ld` reports each
access of a `tcgen05.ld` issued at `j` before it (S:42140–42141): the edge from a load's read of a cell to what follows
the wait (a before-fence, a barrier, the free). -/
theorem ld_reports {y j s : E} {t : I.Th} {r : I.Rec} {k : Nat} (hy : G.Issued y j .tcLd) (hacc : G.obj y = false)
    (hpo : G.po j s) (hs : G.ev s = .own t r k (.asyncWait .tcLd)) : G.CompletedBy y s :=
  ⟨hacc, .inr ⟨j, .tcLd, hy, by simp [TrackedByArm, hs, hpo]⟩⟩

/-- **An exit's causality.** An access `x` with an exit `s` is caused before every access `y` of an operation whose
issue `i` `s` reaches in base causality, both of one proxy, generic or performed in one CTA (`ProxyPreserved`'s first
arm, S:7346–7351), given `x ≠ y`. With `BaseAcyclic` on base
causality alone, the issue edge and the completion are no steps of the order, so `x ≠ y` no longer follows from the
cycle closing: the caller supplies it (an MMA's write and the `tcgen05.ld`'s read differ by kind). The
after-fence-to-issue step of `BasePath` is program order with no execution-precedence counterpart (the after-fence waits
for nothing), so No Thin Air does not close this cycle. -/
theorem exit_cause {x s i y : E} (hx : G.CarriedBy x s) (hb : G.BasePath s i) (hy : G.IssueEdge i y)
    (hne : x ≠ y) (hp : G.proxy x = G.proxy y) (hc : G.proxy x = .generic ∨ G.ctaOf x = G.ctaOf y) : G.Cause x y :=
  .inl ⟨hne, .inl ⟨⟨s, i, .single hx, .single (.inl hy), .single hb⟩, hp, hc⟩⟩

theorem tcgen05_of_asyncOp {i : E} {c : AsyncOp} (h : G.asyncOp i = some c) : G.tcgen05 i = c.tcgen05 := by
  cases he : G.ev i with
  | own t r k a => cases a <;> simp_all [asyncOp,tcgen05]
  | _ => simp [asyncOp,he] at h

/-- **A reported access reaches past an after-fence.** An access `x` the signal `s` reports (the multiply's write) is
caused before the access `y` of an operation issued at `i` (the `tcgen05.ld`), where `s` synchronizes with an event `q`
(the wait), `q` is program-ordered before an after-fence `f` and `f`
before `i`, a `tcgen05` instruction (`CausalPo`: every earlier instruction passes to the after-fence, which
passes to later `tcgen05` instructions only, D-ORD); both accesses of one proxy, generic or performed in one CTA (`exit_cause`). -/
theorem rep_after_fence {x s q f i y : E} (hx : G.CompletedBy x s) (hsq : G.Sync s q) (hqr : ¬G.IsRestrictedFence q)
    (hqf : G.po q f) {t : I.Th} {r : I.Rec} {k : Nat}
    (hf : G.ev f = .own t r k (.fence .tcAfter)) (hfi : G.po f i) (hti : G.tcgen05 i = true) (hy : G.IssueEdge i y)
    (hne : x ≠ y) (hp : G.proxy x = G.proxy y) (hc : G.proxy x = .generic ∨ G.ctaOf x = G.ctaOf y) : G.Cause x y := by
  -- a signal and a completion are no restricted fence
  have hs : ¬G.IsRestrictedFence s := by
    rintro ⟨t, r, k, c, hf⟩
    rcases hx.2 with ⟨-, hsig⟩ | ⟨j, c, -, harm⟩
    · simp [obj, acc?, hf] at hsig
    · simp [TrackedByArm, hf] at harm
  exact exit_cause (.inl hx)
    ((Sync.base hsq hs hqr).trans ((CausalPo.base ⟨hqf, by simp [tcAfterFence, hf]⟩).trans
      (CausalPo.base ⟨hfi, .inl (by rw [hti]; simp [tcgen05, hf])⟩))) hy hne hp hc

/-- **The hand-off through an mbarrier.** On an mbarrier initialized by `i0` whose writes after it are arrivals `A`
(`LemSync.mb_obs_all`'s premises), an access `x` that an arrival `s ∈ A` reports (the multiply's write, reported by the
commit's signal, releasing) is caused before the access `y` of an operation issued at `i` (the `tcgen05.ld`) after an
after-fence `f` after an acquiring first-phase wait `q` on the object that returned. -/
theorem mb_rep_after_fence [DecidableEq E] (h : G.Admitted) {A : Finset E} {i0 : E} {t0 : I.Th} {r0 : I.Rec} {k0 : Nat}
    {fp0 : List I.Loc} {c : MbCount}
    (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩))
    (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
    (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
      G.wv a = (Upd.mbStep 1 0 (G.rv a)).getD (G.rv a))
    (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b) (hc : A.card ≤ c.1)
    {x s q f i y : E} (hsA : s ∈ A) (hrel : G.rel s = true) (hx : G.CompletedBy x s)
    {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩)) (hql : G.SameFp q i0)
    (hacq : G.acq q = true) (hqf : G.po q f) {tf : I.Th} {rf : I.Rec} {kf : Nat} (hf : G.ev f = .own tf rf kf (.fence .tcAfter))
    (hfi : G.po f i) (hti : G.tcgen05 i = true) (hy : G.IssueEdge i y)
    (hne : x ≠ y) (px : G.proxy x = .generic) (py : G.proxy y = .generic) : G.Cause x y := by
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hsync := LemSync.handoff_sync (harr s hsA).2.1 hrel hq hacq
    (LemSync.mb_obs_all (da := fun _ => 1) (dt := fun _ => 0) h hw hi0 hci harr hs
      (fun S hS => ⟨by simpa using (Finset.card_le_card hS).trans hc, by simp [MbState.txOk], .inl (by simp)⟩)
      (fun S hS h1 _ => Finset.eq_of_subset_of_card_le hS (by simp at h1; omega)) hq hql s hsA)
    (hs s hsA q hrd hql (not_init_own hq))
  exact rep_after_fence hx hsync (not_restrictedFence_acc hq) hqf hf hfi hti hy hne (px.trans py.symm) (.inl px)

/-- **A read between two writes reads the first.** A read `y` of byte `l` (not `ld.global.nc`) caused after a write `x`
of it, where every other non-initial write of `l` is caused before `x` or after `y`, reads `l` from `x`: the byte has a
source (`rf_total`), and that source is `x` (`LemLast.reads_last`). -/
theorem rf_between (h : G.Admitted) {x y : E} {l : I.Loc} (hy : G.Reads y) (hyl : G.In y l) (hyi : ¬G.IsInit y)
    (hyn : ¬G.IsNc y) (hx : G.Writes x) (hxl : G.In x l) (hxi : ¬G.IsInit x) (hne : x ≠ y) (hxy : G.Cause x y)
    (hw : ∀ w, G.Writes w → G.In w l → ¬G.IsInit w → w ≠ x → G.Cause w x ∨ G.Cause y w) : G.rf x l y := by
  obtain ⟨w, hrf⟩ := h.wf.rf_total y l hy hyl
  obtain rfl := LemLast.reads_last h hrf hyi hyn hx hxl hxi hne hxy fun w' hw' hl' hi' hne' _ => hw w' hw' hl' hi' hne'
  exact hrf

end Lachesis.Exec

#print axioms Lachesis.Exec.proxy_async
#print axioms Lachesis.Exec.exit_cause
#print axioms Lachesis.Exec.rep_after_fence
#print axioms Lachesis.Exec.mb_rep_after_fence
#print axioms Lachesis.Exec.rf_between
#print axioms Lachesis.Exec.ld_reports
