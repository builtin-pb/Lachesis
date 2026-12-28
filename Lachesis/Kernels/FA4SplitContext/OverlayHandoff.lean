import Kernels.FA4SplitContext.OverlayRearm
import Kernels.FA4SplitContext.Sites

/-! # Two words and the F2568 release

Both waits are evaluated on the actual mbarrier histories. The second Q
stage admits F1678 after its drain. Neither phase is assumed complete. -/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]

theorem q_overwrite (h : G.Admitted)
    {C D A : Finset E} {i u : E} {da : E → Nat} {dt : E → Int}
    (obj : MbObj G D i ⟨1,by decide⟩)
    (arr : ∀ a ∈ D, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (bytes : ∀ a ∈ C, dt a = 65536 * (da a : Int) - 16384)
    (bound : C.card ≤ 4) (one : C.sum da ≤ 1)
    (extra : D = C ∨ ∃ z d td rd kd fd vd,
      D = insert z C ∧ da z = 1 ∧ dt z = 49152 ∧
      G.ev d = .own td rd kd (.acc ⟨fd, .read (.strong .acquire .cta)
        (.wait (.parity false)) vd⟩) ∧ G.SameFp d i ∧ G.po d z)
    (final : MbWord G A u ⟨1,by decide⟩) (atMost : A.card ≤ 1)
    {x jx s q f j a r y : E} {t tx tr : I.Th} {bx b bq bj br : I.Rec}
    {ix iq ir k kj : Nat} {fq fa fr fs : List I.Loc} {vq va vr vs : Val}
    {w : Access I.Loc E .unit}
    (load : G.ev jx = .own tx bx ix (.issue .bulkMb))
    (fill : G.ev x = .unit jx w) (nw : w.op.obj = false)
    (shared : ∀ l ∈ w.fp, G.space l = .shared)
    (done : G.ev s = .unit jx (.signal fs (.mb 0 (-16384)) vs)) (sc : s ∈ C)
    (waitQ : G.ev q = .own t bq iq (.acc ⟨fq, .read (.strong .acquire .cta)
      (.wait (.parity false)) vq⟩)) (atQ : G.SameFp q i)
    (before : G.po q f)
    (fence : G.ev f = .own t b k (.fence (.thread .release .cta)))
    (after : G.po f j) (commit : G.ev j = .own t bj kj (.issue .commit))
    (signal : G.ev a = .unit j (.signal fa (.mb 1 0) va)) (aa : a ∈ A)
    (same : G.ctaOf f = G.ctaOf r)
    (waitA : G.ev r = .own tr br ir (.acc ⟨fr, .read (.strong .acquire .cta)
      (.wait (.parity false)) vr⟩)) (atA : G.SameFp r u)
    (store : G.po r y) (plain : G.tcgen05 y = false) (py : G.proxy y = .generic)
    (data : ∀ b, w.op.operand? ≠ some (.map b) := by simp [Op.operand?])
    (addr : G.address x = G.address y := by simp) :
    C.card = 4 ∧ A.card = 1 ∧ G.Cause x y := by
  have sub : C ⊆ D := by
    rcases extra with rfl|⟨z,_,_,_,_,_,_,e,_⟩
    · exact Finset.Subset.refl _
    · rw [e]; exact Finset.subset_insert _ _
  have strong := obj.strong s (sub sc) q
    (by simp [Reads, acc?, waitQ, Op.reads]) atQ (not_init_own waitQ)
  have seen : C.card = 4 ∧ ∀ a ∈ C, G.Obs a q := by
    rcases extra with eq|⟨z,d,td,rd,kd,fd,vd,eq,za,zt,drain,ds,po⟩
    · subst D
      exact (q_phase h obj arr bytes bound one waitQ atQ).2
    · subst D
      exact (q_rearmed h obj arr bytes bound one za zt drain ds po waitQ atQ).2
  obtain ⟨full,obs⟩ := commit_phase h final atMost waitA atA
  obtain ⟨bulk,cp⟩ := Copy.unit_completes load rfl fill nw done
    (by simp [Access.signal, Op.obj, Upd.obj])
  have px := proxy_async (c := .bulkMb) fill nw (by simp [asyncOp, load]) rfl
    (fun l hl => by simp [shared l hl]) data
  exact ⟨seen.1, full, q_fill_via_F2568 bulk cp px (arr s (sub sc)).2.1
    (by simp [rel, acc?, done, Access.signal, Op.rel]) (seen.2 s sc) strong waitQ before
    fence after (by simp [asyncOp, commit]) signal (obs a aa) same waitA store plain py addr⟩

#print axioms q_overwrite
end Lachesis.FA4SplitContext
