import Kernels.AllReduce.Bar.Before
import Kernels.AllReduce.Bar.Progress
import Kernels.AllReduce.CountPending

/-! # Classifying the wait in an unfinished norm thread -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C) (P : ∀ t, σ.H.Prefix t)
    (N : History.NormPlans P) {e : σ.E} {t : S.Thread} {i k : Nat} {x : Ev Location}

private theorem before_grid (ht : 8 ≤ t.1.val%16) (wait : σ.X.WaitsAt σ.D e)
    (ev : σ.X.ev e = .own t (t,i) k x) (hi : i < Norm.gridAt t.2.2.val (N t ht).saveAt) :
    (i = entry t.1.val+48 ∨ entry t.1.val+52 < i) ∧
    ((i,(P t).recd i) ∈ (N t ht).tests ∨
      (∃ m v, k = 1 ∧ x = .acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩) ∨
      ∃ d : CtaBar, i = d.pos N t ht ∧ k = 3) := by
  have bl := wait.2.1
  cases x <;> simp [blocks,acc?,ev] at bl
  rename_i a
  have b : a.op.blocks := by cases a with | mk l op => cases op <;> exact bl
  obtain ⟨lo,case⟩ := (N t ht).blocked hi (σ.wait_own (P t) wait ev) b
  refine ⟨lo,?_⟩
  rcases case with poll|⟨m,v,hk,rfl⟩|⟨eq|eq,hk⟩
  · exact .inl poll
  · exact .inr (.inl ⟨m,v,hk,rfl⟩)
  · exact .inr (.inr ⟨.count,eq,hk⟩)
  · exact .inr (.inr ⟨.sums,eq,hk⟩)

theorem norm_wait (ht : 8 ≤ t.1.val%16) (wait : σ.X.WaitsAt σ.D e)
    (ev : σ.X.ev e = .own t (t,i) k x) (hi : i < Norm.gridAt t.2.2.val (N t ht).saveAt) :
    (i,(P t).recd i) ∈ (N t ht).tests ∨
      (∃ m v, k = 1 ∧ x = .acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩) ∨
      ∃ d : CtaBar, i = d.pos N t ht ∧ k = 3 :=
  (σ.before_grid P N ht wait ev hi).2

include N in
theorem past_increment (ht : 8 ≤ t.1.val%16) (lane : t.2.2.val = 0)
    (wait : σ.X.WaitsAt σ.D e) (ev : σ.X.ev e = .own t (t,i) k x)
    (past : entry t.1.val+48 < i) : entry t.1.val+52 < i := by
  rcases lt_or_ge i (Norm.gridAt t.2.2.val (N t ht).saveAt) with hi|hi
  · exact (σ.before_grid P N ht wait ev hi).1.resolve_left past.ne'
  · exact ((N t ht).increment lane).1.trans_le hi

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.norm_wait
#print axioms Lachesis.AllReduce.Stall.past_increment
