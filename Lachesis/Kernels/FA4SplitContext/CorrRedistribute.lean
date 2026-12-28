import Kernels.FA4SplitContext.CorrLowerRows
import Kernels.FA4SplitContext.CorrUpperRows
import Kernels.FA4SplitContext.CorrLastRows
import Kernels.FA4SplitContext.CorrFirstRow
import Kernels.FA4SplitContext.CorrFirstAddress

/-! # From the correction barrier to the next half, or to log sums -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

def distribution (k : KLaunch) (x tid u : Nat) (z : Packed) :=
  let row := fun j => B.later k tid u j z
  preloads x tid u z ++ B.firstRow k x tid u z ++
    row 1 ++ row 2 ++ row 3 ++ row 4 ++ row 5 ++ row 6 ++ row 7

def cleared (tid x u : Nat) (F : Nat → Final) :=
  let old := B.across tid x (F 0)
  if u=0 then old else raw1 (F 1) old

include H ht in
set_option maxRecDepth 24576 in
set_option maxHeartbeats 1600000 in
theorem redistributed (u : Nat) (st : u=0 ∨ u=1) (F : Nat → Final) (z : Packed)
    (next : Walk (S.prog.env t) n (4635+606*u) m (B.cleared t.2.2.val t.2.1.val u F) tail) :
    Walk (S.prog.env t) (n+(191-u)) (4444+607*u) m (B.inlet t.2.2.val t.2.1.val u F)
      (B.distribution p.ℓ t.2.1.val t.2.2.val u z ++ tail) := by
  simp only [distribution,List.append_assoc]
  rcases st with rfl|rfl
  · refine B.transpose H ht 0 (.inl rfl) F z ?_
    refine B.first_address H ht F z ?_
    refine B.first_row H ht F z (.inl rfl) ?_
    refine B.lower_rows H ht F z 1 (by decide) (by decide) ?_
    refine B.lower_rows H ht F z 2 (by decide) (by decide) ?_
    refine B.lower_rows H ht F z 3 (by decide) (by decide) ?_
    refine B.lower_rows H ht F z 4 (by decide) (by decide) ?_
    refine B.lower_rows H ht F z 5 (by decide) (by decide) ?_
    refine B.last_rows H ht F z (.inl rfl) 6 (.inl rfl) ?_
    refine B.last_rows H ht F z (.inl rfl) 7 (.inr rfl) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · refine B.transpose H ht 1 (.inr rfl) F z ?_
    refine B.second_address H ht F z ?_
    refine B.first_row H ht F z (.inr rfl) ?_
    refine B.upper_rows H ht F z 1 (by decide) (by decide) ?_
    refine B.upper_rows H ht F z 2 (by decide) (by decide) ?_
    refine B.upper_rows H ht F z 3 (by decide) (by decide) ?_
    refine B.upper_rows H ht F z 4 (by decide) (by decide) ?_
    refine B.upper_rows H ht F z 5 (by decide) (by decide) ?_
    refine B.last_rows H ht F z (.inr rfl) 6 (.inl rfl) ?_
    refine B.last_rows H ht F z (.inr rfl) 7 (.inr rfl) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.redistributed
