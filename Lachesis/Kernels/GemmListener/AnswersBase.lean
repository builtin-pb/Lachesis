import Kernels.GemmListener.Place
import Proofs.Kit.Commit

/-! # Events of a world, by the records that they come from

General facts, of any place: an event's record, its unit's record, order in a thread, order through a pair of restricted fences, and order into a write of the asynchronous proxy.
-/

namespace Lachesis

/-- **Order through a proxy fence** into a write of the asynchronous proxy: `x` has come to the surface at `f`, and `g`, a fence of the write's block, is on its path. -/
theorem Exec.Cause.into {I : Ids} [I.One] {E : Type} {G : Exec I E} {x f g y : E} (hne : x ≠ y) (hf : G.BaseCause x f) (hx : G.Surfaces x f) (hg : G.ProxyFence g g y) (h : G.Along x f g) (h' : G.Along x g y) : G.Cause x y :=
  .inl ⟨hne, .inr ⟨f, hf, hx, .inr ⟨g, g, hg, .inl ⟨by simp, h⟩, .refl, h'⟩⟩⟩

namespace GemmListener.Ans
open Front Exec

/-- Plain accesses of a place, one after another, each read behind a write. -/
theorem held_of_plain {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {T : E → Prop} {done : Prop} (ha : G.Admitted)
    (classify : ∀ {e}, ¬G.IsInit e → G.In e l → T e) (inside : ∀ {e}, T e → G.In e l) (initial : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e) (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.Writes e → e ≠ x → ¬G.SameUnit e x → G.Cause e x ∨ G.Cause x e)
    (cover : ∀ {e}, T e → G.Reads e → ∃ x, T x ∧ G.Writes x ∧ x ≠ e ∧ G.Cause x e) : Held G l done := by
  refine ⟨fun hne hw _ hi hi' hl hl' hu => .inr ((order (classify hi hl) (classify hi' hl') hw hne hu).imp_right .inl), ?_, ?_, ?_, ?_, ?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · obtain ⟨x, hx, hxw, hne, hc⟩ := cover (classify hi hl) hr
      by_cases he : w = x
      · subst w; exact .inl (num hx hxw)
      · exact .inr (.inr ⟨x, hxw, inside hx, ha.wf.co_init _ _ h hxw ⟨l, hl', inside hx⟩ he, hne, hc⟩)
    · exact .inl (num (classify h hl') hw)
  · intro hf e hi _ hl op hop
    obtain ⟨ho, _, hd⟩ := data (classify hi hl)
    exact hd op hop fun hr => hf.value ha hr ho
  · intro a b hc _ ho _ _ hl _
    by_cases hi : G.IsInit a
    · rw [initial hi hl] at ho; cases ho
    · obtain ⟨_, hv⟩ := num (classify hi hl) (ha.wf.co_wf _ _ hc).1; rw [hv] at ho; cases ho
  · exact fun _ e hi _ hl hs => ((data (classify hi hl)).2.1 hs).elim
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num (classify hi hl) hw; rw [hv]; rfl

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

/-! ## Order through a pair of restricted fences -/

/-- A release fence before a thread's own strong arrival heads a release pattern on it. -/
theorem released {runs : Thread k → List Rec} {H : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).ExecutesUpTo runs H) {f a : E} {t : Thread k} {i i1 j1 : Nat} {y : Ev Loc} {b : Bool}
    (hf : H.ev f = .own t (t, i) 0 (.fence (.restricted (.sharedCta b)))) (ha : H.ev a = .own t (t, i1) j1 y) (hi : i < i1) (sa : H.strong a) : H.RelPattern f a :=
  ⟨by simp [rel, hf], .inr ⟨sa, .inl ⟨run_po he hf ha (.inl hi), .inl (by simp [Exec.Writes, acc?, hf])⟩⟩⟩

/-- A release fence of a block's shared memory that heads a pattern on `a`, an acquire fence of the cluster's behind the relaxed wait that sees `a`: what touches only shared memory of that block goes through. -/
theorem fences {runs : Thread k → List Rec} {H : Exec (ids (Thread k) Nat Nat Loc) E} (S : Setup k d) (he : (k.prog d).ExecutesUpTo runs H) {f a q g z : E} {t u : Thread k} {i i' i1' j1' : Nat} {y' : Ev Loc} {b : Bool}
    (hf : H.ev f = .own t (t, i) 0 (.fence (.restricted (.sharedCta b)))) (hg : H.ev g = .own u (u, i') 0 (.fence (.restricted (.sharedCluster b))))
    (hr : H.RelPattern f a) (hq : H.ev q = .own u (u, i1') j1' y') (hi' : i1' < i') (sq : H.strong q) (hh : H.HeadsAcquire q) (ho : H.Obs a q) (hc : World.clu t = World.clu u)
    (hz : H.IsMemOp z) (hl : ∀ l, H.In z l → H.space l = .shared ∧ H.home l = t.1.val) : H.Along z f g := by
  have hm : H.MorallyStrong f g := by
    refine ⟨.inr ⟨?_, ?_⟩, by rw [proxy_own hf, proxy_own hg], fun h => ?_⟩
    · simp [ScopeIncludes, scope?, hf, run_clu he S hf, run_clu he S hg, hc]
    · simp [ScopeIncludes, scope?, hg, run_clu he S hf, run_clu he S hg, hc]
    · simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, hf] at h
  refine .single (.inr (.inl ⟨⟨.inr ⟨a, q, hr, ho, ⟨hh, by simp [acq, hg], .inr ⟨sq, run_po he hq hg (.inl hi'), .inl (by simp [Exec.Reads, acc?, hg])⟩⟩⟩, hm, ?_⟩, ?_, ?_⟩))
  · rintro rfl; rw [hf] at hg; cases hg
  · simp only [Restricts, hf, he.own_cta hf]; exact ⟨hz, hl⟩
  · simp only [Restricts, hg, run_clu he S hg]
    refine ⟨hz, fun l h => ⟨(hl l h).1, ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, hcl, -⟩ := id he
    rw [(hl l h).2, hcl]; exact (S.clu_eq _).trans hc
end GemmListener.Ans
end Lachesis
