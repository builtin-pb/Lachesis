import Kernels.MoeDispatch.Send.Times

/-! # The moments that depend on all four ballots

Even an unelected lane reaches the map stores after its final ballot.
An elected lane also has a ticket before it reaches the first map.
-/

namespace Lachesis.Dispatch.Send.Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u : Nat}
    (p : Plan P j r n z u)

theorem offer_le {m : Nat} (hm : m < 4) : p.offerAt m ≤ p.offerAt 3 := by
  interval_cases m <;> simp [offerAt,voteStep]

theorem id_offer (hu : u < 8) (m : Nat) : rowAt t.1.val n + 2 + 11 < p.offerAt m := by
  simp only [offerAt,voteStep,Lane.voteAt,labelEnd,idEnd,hu,↓reduceIte]
  split_ifs <;> omega

private theorem offer_alloc : p.offerAt 3 < p.a.lane.allocAt (rowAt t.1.val n) u := by
  unfold offerAt voteStep Lane.allocAt
  split <;> omega

theorem offer_add : p.offerAt 3 < p.addStep :=
  p.offer_alloc.trans_le (Nat.le_add_right _ _)

theorem offer_map : p.offerAt 3 < p.mapStep := by
  apply p.offer_alloc.trans_le
  unfold mapStep Lane.mapAt allocEnd
  split_ifs <;> omega

theorem add_map (won : p.elected) : p.addStep < p.mapStep := by
  rw [addStep,mapStep,Lane.mapAt,allocEnd,ite_eq_left won.1,ite_eq_left won.2]
  omega

theorem map_cell (d : Nat) : p.mapStep+15 < p.cellStep d := by
  unfold cellStep Lane.cellsAt mapStep
  omega

theorem offer_cell (d : Nat) : p.offerAt 3 < p.cellStep d :=
  p.offer_map.trans ((Nat.le_add_right _ 15).trans_lt (p.map_cell d))

theorem offer_gate (hu : u < 8) : p.offerAt 3 < p.gate :=
  (p.offer_cell 0).trans (p.before_gate hu 0 (by decide))

end Lachesis.Dispatch.Send.Plan
