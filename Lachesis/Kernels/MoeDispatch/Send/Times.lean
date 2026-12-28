import Kernels.MoeDispatch.Send.Visit

/-! # Within the copy loop

A store, if issued, is preceded by the pointer and source reads,
and finishes before the next column. A lane completes all eight
columns before it meets the block again. -/

namespace Lachesis.Dispatch.Send

namespace Loop
variable {A : Type} {next : Nat → Nat → A → Nat} {i : Nat} {d : Nat → A}
theorem increasing (grows : ∀ k j x, j < next k j x) : StrictMono (pos next i d) :=
  strictMono_nat_of_lt_succ fun k => grows k _ _

theorem begin_le (grows : ∀ k j x, j < next k j x) (n : Nat) : i ≤ pos next i d n :=
  (increasing (i:=i) (d:=d) grows).monotone (Nat.zero_le n)

end Loop

theorem col_grows {u : Nat} (a i : Nat) (d : VectorRead) : i < nextCol u a i d := by
  unfold nextCol; split_ifs <;> omega

namespace Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u d k a : Nat}
    (p : Plan P j r n z u)

theorem after_gate : p.gate < p.colStep a := by
  have h : p.gate+5 ≤ p.colStep a := Loop.begin_le col_grows _
  omega

theorem before_col (hk : Owns d u k) : p.vecStep k < p.colStep a := by
  apply lt_trans _ p.after_gate
  have active := hk.active
  have bounds := hk.bounds
  rw [vecStep,gate,Batch.gate,sourceEnd,ite_eq_right active]
  split <;> omega

theorem column_end (hk : Owns d u k) (ha : a < 8) : p.colStep (a+1) ≤ p.sent := by
  rw [sent,Batch.sent,fanEnd,ite_eq_right hk.active]
  exact (Loop.increasing col_grows).monotone ha

theorem before_sent (hk : Owns d u k) (ha : a < 8) (go : ¬skip (p.a.ptr a)) :
    p.storeStep k a < p.sent := by
  apply lt_of_lt_of_le _ (p.column_end hk ha)
  change p.colStep a+6+3*k < nextCol u a (p.colStep a) (p.a.ptr a)
  rw [nextCol,ite_eq_right go]
  have bounds := hk.bounds
  split_ifs <;> omega

theorem before_gate (hu : u < 8) (d : Nat) (hd : d < 4) : p.cellStep d < p.gate := by
  have hw : u < 32 := by omega
  simp only [cellStep,occupied,gate,Batch.gate,sourceEnd,Batch.sourceAt,Lane.routeEnd,hu,hw,↓reduceIte,cellsEnd]
  split_ifs <;> omega

end Plan
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.Plan.before_sent
