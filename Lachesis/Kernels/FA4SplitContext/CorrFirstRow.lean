import Kernels.FA4SplitContext.CorrStanding

/-! # The four lazy shared loads for the first row -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem first_row (F : Nat → Final) (z : Packed) {u : Nat} (st : u=0 ∨ u=1)
    (next : Walk (S.prog.env t) n (resume u 0) m
      (B.standing t.2.2.val t.2.1.val u F z) tail) :
    Walk (S.prog.env t) (n+18) (4510+591*u) m
      ((4568+637*u,B.rows.rest t.2.2.val (128*u))::B.standing t.2.2.val t.2.1.val u F z)
      (B.firstRow p.ℓ t.2.1.val t.2.2.val u z ++ tail) := by
  let tid := t.2.2.val
  have code := Tile.text H ht
  have hu : u<2 := by omega
  have low := B.inside tid t.2.1.val u st F z
  have test := B.skip H.contract (tid:=tid) (j:=0) hu (by decide)
  have addr := (gathered hu (Tile.limits H ht).2).2
  unfold firstRow
  by_cases valid : B.has tid u 0
  · rw [if_pos valid,List.append_assoc]
    rcases st with rfl|rfl
    all_goals
      refine Go.alu code rfl rfl rfl rfl rfl test ?_
      refine Go.past code rfl rfl rfl (ind_zero (not_not.mpr valid)) ?_
      iterate 7 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu code rfl rfl rfl rfl rfl addr ?_
      refine extract H ht hu z 0 3 (by decide) (by decide) rfl rfl rfl ?_
      refine extract H ht hu z 0 2 (by decide) (by decide) rfl rfl rfl ?_
      refine extract H ht hu z 0 1 (by decide) (by decide) rfl rfl rfl ?_
      refine extract H ht hu z 0 0 (by decide) (by decide) rfl rfl rfl ?_
      refine B.push H ht hu valid z (by decide) rfl rfl rfl rfl rfl ?_
      exact trim 18 low rfl rfl next
  rw [if_neg valid,List.nil_append]
  rcases st with rfl|rfl
  all_goals
    refine Go.alu code rfl rfl rfl rfl rfl test ?_
    refine Go.taken code rfl rfl rfl (ind_ne.mpr valid) ?_
    exact trim 2 low rfl rfl (Go.mono next (by omega))

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.first_row
