import Kernels.TopkMask.LaneAccess

/-! # The two places a meeting can stop

A stopped lane has itself arrived in the warp. If it has passed
that wait, only a block barrier can still hold it, and its record
then contains the CTA arrival as well.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches} {E : Type} {t : S.Thread} {m pc i k j : Nat} {r : Record}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {b : E} {x : Ev (Option Nat × Loc)}

theorem Meeting.wait_cases (hm : Meeting t m pc r) (H : History S)
    (he : X.ev b = .own t (t,i) k x)
    (hr : (r.own[k]?).bind (·[j]?) = some x) (block : X.blocks b) :
    (∃ v, (r.own[0]?).bind (·[1]?) = some (.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none v⟩)) ∧
    ((k = 1 ∧ ∃ w, x = .acc ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached 32)) w⟩) ∨
      k = 3 ∧ ∃ y, r = Bar.arrival (S.prog.env t) pc m y) := by
  cases hm
  case' bar _ y =>
    by_cases yes : Bar.agrees pc y = true <;> simp only [yes,↓reduceIte] at hr ⊢
  case' shuffle _ rep => cases rep
  all_goals
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [Bar.arrival,Bar.failed,record,StepOut.fail,syncEvs,meetEv,barEvs] at hr
  all_goals subst x
  all_goals try (simp [blocks,acc?,he,Op.blocks] at block; done)
  all_goals
    refine ⟨⟨_,rfl⟩,?_⟩
    first
    | exact .inr ⟨rfl,_,rfl⟩
    | refine .inl ⟨rfl,?_⟩
      rw [H.peers]
      exact ⟨_,rfl⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Meeting.wait_cases
