import Kernels.MoeDispatch.Send.Visit

/-! # Within the copy loop

A store, if issued, is preceded by the pointer and source reads,
and finishes before the next column. The iteration and payload
boundaries carry this inequality up to the second barrier. -/

namespace Lachesis.Dispatch.Send

namespace Loop
variable {A : Type} {next : Nat → Nat → A → Nat} {i : Nat} {d : Nat → A}
theorem increasing (grows : ∀ k j x, j < next k j x) : StrictMono (pos next i d) :=
  strictMono_nat_of_lt_succ fun k => grows k _ _

theorem begin_le (grows : ∀ k j x, j < next k j x) (n : Nat) : i ≤ pos next i d n :=
  (increasing (i:=i) (d:=d) grows).monotone (Nat.zero_le n)

end Loop

theorem col_grows (a i : Nat) (d : VectorRead) : i < nextCol a i d := by
  unfold nextCol after; split <;> omega

theorem vec_grows (u d k i : Nat) (c : Copy) : i < c.endStep d u k i := by
  have : i+3 ≤ c.atCol i 8 := Loop.begin_le col_grows _
  unfold Copy.endStep; omega

theorem payload_grows (u d i : Nat) (a : Transfers) : i < payloadEnd u d i a := by
  have : start i d u ≤ tailAt u d i a := Loop.begin_le (vec_grows u d) _
  have early : i < start i d u := by unfold start; split <;> omega
  unfold payloadEnd; omega

namespace Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u d k a : Nat}
    (p : Plan P j r n z u)

theorem before_vec : p.gate < p.vecStep d k := by
  have h : p.gate+1+12 ≤ p.payloadStep d := Loop.begin_le (payload_grows u) _
  have h' : start (p.payloadStep d) d u ≤ p.vecStep d k := Loop.begin_le (vec_grows u d) _
  unfold start at h'; split at h' <;> omega

theorem before_col : p.vecStep d k + 2 < p.colStep d k a := Loop.begin_le col_grows _

theorem after_gate : p.gate < p.colStep d k a :=
  lt_trans (lt_trans p.before_vec (Nat.lt_add_of_pos_right (by decide : 0 < 2))) p.before_col

theorem column_end (hd : d < 4) (hk : k < iters d u) (ha : a < 8) :
    p.colStep d k (a+1) ≤ p.sent := by
  have cols : p.colStep d k (a+1) ≤ p.colStep d k 8 := (Loop.increasing col_grows).monotone ha
  have next : p.colStep d k 8 ≤ p.vecStep d (k+1) := Nat.le_add_right _ _
  have vecs : p.vecStep d (k+1) ≤ p.vecStep d (iters d u) := (Loop.increasing (vec_grows u d)).monotone hk
  have last : p.vecStep d (iters d u) ≤ p.payloadStep (d+1) := Nat.le_add_right _ 3
  have all : p.payloadStep (d+1) ≤ p.sent := (Loop.increasing (payload_grows u)).monotone hd
  exact cols.trans (next.trans (vecs.trans (last.trans all)))

theorem before_sent (hd : d < 4) (hk : k < iters d u) (ha : a < 8)
    (go : ¬skip (p.ptr d k a)) : p.colStep d k a+4 < p.sent := by
  have bound := p.column_end hd hk ha
  rw [show p.colStep d k (a+1) = p.colStep d k a+5 from ite_eq_right go] at bound
  exact bound

theorem before_gate (hu : u < 8) (d : Nat) (hd : d < 4) : p.cellStep d < p.gate := by
  have hw : u < 32 := by omega
  simp only [cellStep,occupied,gate,Batch.gate,Lane.barAt,hu,hw,↓reduceIte,cellsEnd]
  split_ifs <;> omega

end Plan
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.Plan.before_sent
