import Kernels.FA4SplitContext.CorrStanding

/-! # Last two guards in each half -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem last_rows (F : Nat → Final) (z : Packed) {u : Nat} (st : u=0 ∨ u=1)
    (j : Nat) (hj : j=6 ∨ j=7)
    (next : Walk (S.prog.env t) n (resume u j) m
      (B.left t.2.2.val t.2.1.val u (j+1) F z) tail) :
    Walk (S.prog.env t) (n+7) (resume u (j-1)) m
      (B.left t.2.2.val t.2.1.val u j F z)
      (B.later p.ℓ t.2.2.val u j z ++ tail) := by
  let tid := t.2.2.val
  have code := Tile.text H ht
  have low : Below (4652+652*u) (B.left tid t.2.1.val u j F z) := by
    apply below ((B.inside tid t.2.1.val u st F z).grow (by unfold ceiling; omega))
    rcases st with rfl|rfl <;> rcases hj with rfl|rfl <;> rfl
  have hu : u<2 := by omega
  have good : j<8 := by omega
  have test := B.skip H.contract (tid:=tid) hu good
  have mad := group_mad B.rows (tid:=tid) (stage:=128*u) (off:=16*j) (by omega)
  unfold later
  by_cases valid : B.has tid u j
  · rw [if_pos valid]
    rcases st with rfl|rfl <;> rcases hj with rfl|rfl
    all_goals
      refine Go.alu code rfl rfl rfl rfl rfl test ?_
      refine Go.past code rfl rfl rfl (ind_zero (not_not.mpr valid)) ?_
      refine Go.alu code rfl rfl rfl rfl rfl mad ?_
      refine B.push H ht hu valid z good rfl rfl rfl rfl rfl ?_
      exact trim 2 low rfl rfl next
  rw [if_neg valid,List.nil_append]
  rcases st with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals
    refine Go.alu code rfl rfl rfl rfl rfl test ?_
    refine Go.taken code rfl rfl rfl (ind_ne.mpr valid) ?_
    exact trim 1 low rfl rfl (Go.mono next (by omega))

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.last_rows
