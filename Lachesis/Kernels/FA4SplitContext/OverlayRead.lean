import Kernels.FA4SplitContext.OverlayHandoff

/-! # The other half of the Q / partial overlap

For reads the final commit itself reports the MMAs. The generic writer
crosses from the async proxy at F4776 or F5422. -/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]

theorem q_read_overwrite (h : G.Admitted) {A : Finset E} {u : E}
    (final : MbWord G A u ⟨1,by decide⟩) (atMost : A.card ≤ 1)
    {x j jx a r f y : E} {op : AsyncOp}
    (issued : G.Issued x jx op) (nx : G.obj x = false) (tc : op.committed = true)
    (ordered : G.po jx j) (commit : G.asyncOp j = some .commit)
    {fa fr : List I.Loc} {va vr : Val} {t : I.Th} {b br : I.Rec} {k kr : Nat}
    (signal : G.ev a = .unit j (.signal fa (.mb 1 0) va)) (aa : a ∈ A)
    (waitA : G.ev r = .own t br kr (.acc ⟨fr, .read (.strong .acquire .cta)
      (.wait (.parity false)) vr⟩)) (atA : G.SameFp r u)
    (before : G.po r f) (hf : G.ev f = .own t b k (.fence (.proxy (.sp .shared))))
    (async : G.proxy x = .async) (same : G.ctaOf x = G.ctaOf f)
    (shared : ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f)
    (store : G.po f y) (plain : G.tcgen05 y = false) (py : G.proxy y = .generic)
    (addr : G.address x = G.address y := by simp) : G.Cause x y := by
  have reports := commit_reports issued nx tc ordered commit signal
  have strong := final.strong a aa r
    (by simp [Reads, acc?, waitA, Op.reads]) atA (not_init_own waitA)
  have sync := LemSync.handoff_sync (final.arr a aa).2.1
    (by simp [rel, acc?, signal, Access.signal, Op.rel]) waitA
    (by simp [acq, acc?, waitA, Op.acq]) ((commit_phase h final atMost waitA atA).2 a aa) strong
  have path := (sync.base (LemSync.not_restrictedFence_of_writes (final.arr a aa).2.1)
    (not_restrictedFence_acc waitA)).trans (CausalPo.ordinary before
      (by simp [tcgen05,waitA]) (by simp [tcgen05,hf])).base
  have ne : x ≠ y := by rintro rfl; rw [async] at py; cases py
  exact .inl (.cross ne (reports.reach.path path)
    (.inr (.inl (.shared hf async same shared))) (.inl py)
    (CausalPo.ordinary store (by simp [tcgen05,hf]) plain).base addr)

#print axioms q_read_overwrite
end Lachesis.FA4SplitContext
