import Kernels.FA4SplitContext.SoftPrefix
import Kernels.FA4SplitContext.MatrixControl

/-! # The entry data used by every lane of a live softmax warp -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open W15 (Script)
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {n : Nat} {z : State}
  {xs : List (Entry Location)} {P : Combine.Path H t xs z n}
  (F : Frame H) (D : W15.Domains H)
  (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (ht : t.1.val = 1)

include F R ht in
private theorem decisions (pos : 0 < size B) :
    Script H t (calendar c (t.2.2.val/32) B.b (size B))
      (origin (t.2.2.val/32) B.b (size B)) (setupCount (t.2.2.val/32)+9)
      (choices (S.prog.env t) c (params t) B.b ++
        Prepare.read 2352 (params t 12) 0x3e47c895 :: prefixes p B) :=
  (choice_script ht H pos).append (.load (scale_param H ht _)
    (.load (Matrix.key F R ht B.hb.le _) (.load (Matrix.key F R ht B.hb _) .nil)))

include F D R ht in
theorem beginning (pos : 0 < size B) :
    Guide P (calendar c (t.2.2.val/32) B.b (size B)) 0 0 (priorBlock p f t B) ∧
      meetings (priorBlock p f t B) = origin (t.2.2.val/32) B.b (size B) := by
  obtain ⟨first,num⟩ := initial_guide (P:=P) (b:=B.b) (n:=size B) F D ht rfl
  have rest := decisions F R ht pos
  rw [priorBlock,List.append_assoc]
  constructor
  · refine first.append ?_
    rw [num,Nat.zero_add]
    exact .of_script trivial rest
  rw [W15.meetings_append,num]
  exact rest.total

end Lachesis.FA4SplitContext.Soft
