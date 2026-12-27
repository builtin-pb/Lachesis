import Kernels.SparseAttention.MemoryInputOne

/-! # Unequal ranks name distinct writes -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u a r' p' J : Nat} {e x w y q : H.E}
    {S : Cursor} {op op' : AsyncOp} {v v' : Bool}

private theorem tick_eq (clock : Bank.Clock H) {b b' : MbOp} (left : H.AtTick t n b)
    (right : H.AtTick t n b') (cl : Bank.Cell b.offset) (cr : Bank.Cell b'.offset) :
    b = b' := Option.some.inj ((clock.at_line left cl).symm.trans (clock.at_line right cr))

theorem Query.rank (clock : Bank.Clock H)
    (left : Query H c z e t n r p I v i)
    (right : Query H c z e s m r' p' J v' j) : I = J := by
  obtain ⟨rfl,rfl⟩ := sameFill left.body right.body
  have eq := tick_eq clock left.stamp right.stamp
    (by simp only [MbOp.offset,Bank.Cell,Box.qbar];split <;> omega)
    (by simp only [MbOp.offset,Bank.Cell,Box.qbar];split <;> omega)
  have := left.visit.compare right.visit
  injection eq
  omega

theorem Gather.rank (clock : Bank.Clock H)
    (left : Gather H c z e t n r p I j g i)
    (right : Gather H c z e s m r' p' J b h u) : I+j = J+b := by
  obtain ⟨rfl,rfl⟩ := sameFill left.body right.body
  have eq := tick_eq clock left.stamp right.stamp
    (by have := left.strip; simp only [MbOp.offset,Box.target,Bank.Cell];omega)
    (by have := right.strip; simp only [MbOp.offset,Box.target,Bank.Cell];omega)
  have := left.region
  have := right.region
  injection eq
  omega

theorem Traffic.ne (clock : Bank.Clock H) (left : Traffic H c z e b m)
    (right : Traffic H c z y l n) (lt : b < l)
    (wr : H.X.Writes e ∨ H.X.Writes y) : e ≠ y := by
  rintro rfl
  have wrote := wr.elim id id
  cases left with
  | sample a => exact a.noWrite wrote
  | query a =>
    cases right with
    | sample d' => exact d'.noWrite wrote
    | query d' => have := a.rank clock d';omega
    | gather d' =>
      obtain ⟨rfl,_⟩ := sameFill a.body d'.body
      have := a.issuer.1;have := d'.warp.2.1;omega
    | rope d' =>
      obtain ⟨rfl,_⟩ := sameFill a.body d'.body
      have := a.issuer.1;have := d'.warp;omega
  | gather a =>
    cases right with
    | sample d' => exact d'.noWrite wrote
    | gather d' => have := a.rank clock d';omega
    | query d' =>
      obtain ⟨rfl,_⟩ := sameFill a.body d'.body
      have := a.warp.2.1;have := d'.issuer.1;omega
    | rope d' => have := a.region.1;have := d'.region.1;omega
  | rope a =>
    cases right with
    | sample d' => exact d'.noWrite wrote
    | gather d' => have := a.region.1;have := d'.region.1;omega
    | query d' =>
      obtain ⟨rfl,_⟩ := sameFill a.body d'.body
      have := a.warp;have := d'.issuer.1;omega
    | rope d' =>
      obtain ⟨rfl,rfl⟩ := sameFill a.body d'.body
      exact lt_irrefl _ (a.stamp.before clock d'.stamp a.prior d'.prior
        (by unfold time;split_ifs <;> omega))

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.ne
