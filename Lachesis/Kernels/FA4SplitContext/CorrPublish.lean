import Kernels.FA4SplitContext.CorrOpenVec
import Kernels.FA4SplitContext.CorrMiddleVec
import Kernels.FA4SplitContext.CorrFourthVec
import Kernels.FA4SplitContext.CorrFurtherVec
import Kernels.FA4SplitContext.CorrLastVec
import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.TileSetup

/-! # Publishing the row by the 128-thread correction barrier -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n u keys q pre y : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs} {F : Final}
  (H : History c S p f a) (ht : t.1.val = 1)

noncomputable def publish (t : S.Thread) (u : Nat) (F : Final) :=
  let e := S.prog.env t
  let ops := (List.range 16).flatMap fun j => transfer e t.2.1.val t.2.2.val u j F
  ops ++ [tensorWait e (done u) false, fenceAt (done u+1) .tcBefore,
    fenceAt (done u+2) (.proxy (.sp .shared)), Prepare.named e (done u+3) 1 128 true]

include H ht

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem publish_walk (stage : u=0 ∨ u=1) (low : Below (cut u) b)
    (ok : 0 < keys ∧ keys ≤ 65536) (div : F.recip y)
    (next : Walk (S.prog.env t) n (done u+4) (m+18)
      (late u q pre ++ carry u t.2.2.val keys q pre b) tail) :
    Walk (S.prog.env t) (n+(395-u)) (onDeck u 0) m
      (work t.2.2.val u 0 y ++ carry u t.2.2.val keys q pre b)
      (publish t u F ++ tail) := by
  have code := Tile.text H ht
  have cases' := stage
  simp only [publish,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by rfl,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_assoc]
  rcases stage with rfl|rfl
  all_goals
    refine first_vec H ht cases' low ok div ?_
    refine middle_vec H ht cases' low ok div 1 (.inl rfl) ?_
    refine middle_vec H ht cases' low ok div 2 (.inr rfl) ?_
    refine fourth_vec H ht cases' low ok div ?_
    refine further_vec H ht cases' low ok div 4 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 5 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 6 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 7 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 8 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 9 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 10 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 11 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 12 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 13 (by decide) (by decide) ?_
    refine further_vec H ht cases' low ok div 14 (by decide) (by decide) ?_
    refine last_vec H ht cases' low div ?_
    refine tcWait code rfl rfl ?_
    refine plain_fence code rfl rfl ?_
    refine plain_fence code rfl rfl ?_
    exact syncNamed code (units H ht).1 1 128 true rfl rfl rfl (by decide) next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.publish_walk
