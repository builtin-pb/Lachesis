import Kernels.AllReduce.Clear.Begin

/-! # One sweep for each active part -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow

def Lane.Swept (L : Lane) (κ : Nat) (second : Bool) (rs : Actions) : Prop :=
  Sweep κ L (L.base second) (L.count second) L.first rs

variable {S : Launches} {t : S.Thread} {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {L : Lane} {second : Bool} {i : Nat}

set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

theorem sweep (H : History S L.C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] L.r L.r (L.C.buffer L.r L.r) (3*L.C.size))
    (hn : L.n ≤ 2048) (hx : L.x < L.n) (hy : L.y < 7) (hu : L.u < 128)
    (p : T.Walk i i (start second) 0 L.beginRegs []) :
    ∃ j rs, T.Walk i j (finish second) 0 (L.saved second) rs ∧ L.Swept t.1.val second rs ∧
      j ≤ i+15+22*2^28 := by
  have pos : 0 < L.n := by omega
  have q := active h p
  by_cases hs : second.toNat < L.parts
  · rw [ite_eq_left hs] at q
    have u := select h (by unfold Lane.first; omega) hs q.resume
    have r := q.join u
    by_cases lt : L.first < L.count second
    · rw [ite_eq_left lt] at r
      obtain ⟨k,kb,b⟩ := prepare H h hs r.resume
      obtain ⟨j,rs,l,plan,bound⟩ := loop H h g pos hn lt (L.count_le second) b.resume
      exact ⟨j,rs,(r.join b).join l,plan,by have := L.count_le second; omega⟩
    · rw [ite_eq_right lt] at r
      exact ⟨_,[],r.keep _ (by cases second <;> repeat' first | refine ⟨rfl,?_⟩ | trivial),
        Sweep.done (Nat.le_of_not_lt lt),by omega⟩
  · rw [ite_eq_right hs] at q
    have le : L.count second ≤ L.first := by rw [Lane.count,ite_eq_right hs]; omega
    exact ⟨_,[],q.keep _ (by cases second <;> repeat' first | refine ⟨rfl,?_⟩ | trivial),Sweep.done le,by omega⟩

end Lachesis.AllReduce.Clear

#print axioms Lachesis.AllReduce.Clear.sweep
