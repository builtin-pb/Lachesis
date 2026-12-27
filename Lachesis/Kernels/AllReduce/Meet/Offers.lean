import Kernels.AllReduce.Meet.Lanes

/-! # The operand cannot be missing after a returned shuffle wait -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {i k m x b : Nat} {y : Told} {e : H.E} {P : H.Prefix t}

theorem Meet.offered (hi : i < P.cut) (s : Stages (S:=S) t m x y (P.recd i)) :
    ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m)
      ⟨site (t.2.2.val/32) m,x⟩ y.ins) := by
  rw [ownAt,P.agree _ hi]
  obtain ⟨_,eq,_⟩ := s
  rw [eq]; rfl

namespace History

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned)
    (K : PushPlans P) (N : NormPlans P)
include aligned K N

theorem has_operand (hi : i < (P t).cut) (s : Meet.Stages (S:=S) t m x y ((P t).recd i))
    (ev : H.X.ev e = .own t (t,i) 1
      (.acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) (y.own 1)⟩))
    (z : Fin 32) : (y.ins z).isSome := by
  rw [meet] at ev
  obtain ⟨a,h,zEq⟩ := lanes P aligned K N ev z
  obtain ⟨u,j,v,w,hj,stage,loc,he⟩ := arrival P aligned K N h
  rw [laneOf_own he] at zEq
  have h' := Meet.offered hj stage
  rw [← loc,← meet (S:=S) t] at h'
  have offer := (H.issued.2.1 _ _ _ _ _ _ _ (Meet.offered hi s) z _).mpr
    ⟨u,j,0,0,w.ins,h',zEq⟩
  simp [offer]

theorem slide_ok (ev : H.X.ev e = .own t (t,i) k .fail)
    (s : Meet.Slide (S:=S) t ((P t).recd i)) : False := by
  obtain ⟨m,b,x,y,_,_,_,eq⟩ := s
  have step : Meet.Stages (S:=S) t m (x%2^32) y ((P t).recd i) := eq.symm ▸ Meet.exchange
  have bad : Record.Has ((P t).recd i) k .fail := (P t).own (aligned t) ev
  have late : 1 < k := by
    obtain ⟨j,hj⟩ := bad
    obtain ⟨_,hs,_⟩ := step
    rw [hs] at hj
    rcases k with _|_|k <;> [skip; skip; omega] <;>
      rcases j with _|_|j <;> simp [Norm.rendezvous] at hj
  obtain ⟨a,ha⟩ := (P t).earlier (aligned t) ev rfl step.wait (.inr ⟨rfl,late⟩)
  have yes := has_operand P aligned K N ((P t).seen (aligned t) ev) step ha
    (Norm.source t.2.2.val b)
  obtain ⟨st,hst,hf⟩ := bad.mem
  rw [eq,Norm.exchange,ite_eq_left yes] at hst
  simp [Norm.rendezvous] at hst
  rcases hst with rfl|rfl <;> simp at hf

end History
end Lachesis.AllReduce
