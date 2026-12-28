import Kernels.FA4SplitContext.SoftTurnRules

/-! # Agreement through one descending block -/
namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
open Front Flow Prepare Tile
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {z : State} {j n : Nat}

def timetable (t : S.Thread) (B : Block c) := calendar c (t.2.2.val/32) B.b (size B)
def ordinal (t : S.Thread) (B : Block c) (j : Nat) :=
  origin (t.2.2.val/32) B.b (size B) + 10*j

theorem heard_roll (hj : j < size B) (i : Nat) (hi : i < 10) :
    (timetable t B).site (ordinal t B j+i) = (roll t.2.2.val j i).1 ∧
    (timetable t B).value (ordinal t B j+i) = (roll t.2.2.val j i).2 := by
  simp only [timetable,calendar,ordinal,roll_part hj hi,and_self]

variable {P : Combine.Path H t (trace p f t B (actual H t B)) z n}

private theorem give_guide (hj : j < size B) (last : Nat) :
    Guide P (timetable t B) (ordinal t B j+9) (atBlock p f t B j+16)
      (give f t (if j=0 then 2887 else 3224) ++ [readFlag t last 208 j]) := by
  have h := heard_roll (t:=t) hj 9 (by decide)
  refine .step (.role trivial (.shfl h.1 h.2)) ?_
  by_cases won : lead f t = (S.prog.env t).lane <;> simp only [won,↓reduceIte]
  · exact .step .signal (.step .flag .nil)
  exact .step .flag .nil

private theorem tail_guide (hj : j < size B) :
    Guide P (timetable t B) (ordinal t B j+3) (atBlock p f t B j+7)
      (stores f t (actual H t B) j (if j=0 then 2861 else 3198) ++
        [readFlag t (if j=0 then 2893 else 3229) 208 j]) := by
  have h := heard_roll (t:=t) hj
  cases j <;>
    refine .step (.role trivial (.tcWait (h 3 (by decide)).1 (h 3 (by decide)).2)) ?_ <;>
    refine .step (publish (u:=0) hj (by decide) (h 4 (by decide)).1 (h 4 (by decide)).2) ?_ <;>
    refine .step (.role trivial (.tcWait (h 5 (by decide)).1 (h 5 (by decide)).2)) ?_ <;>
    refine .step .fence (.step .signal ?_) <;>
    refine .step (publish (u:=1) hj (by decide) (h 6 (by decide)).1 (h 6 (by decide)).2) ?_ <;>
    refine .step (.role trivial (.tcWait (h 7 (by decide)).1 (h 7 (by decide)).2)) ?_ <;>
    refine .step .fence (.step (.role trivial (.warp (h 8 (by decide)).1 (h 8 (by decide)).2)) ?_)
  · exact give_guide hj 2893
  exact give_guide hj 3229

theorem turn_guide (N : Numeric H) (U : H.Units) (hj : j < size B) :
    Guide P (timetable t B) (ordinal t B j) (atBlock p f t B j)
      (turn f t (actual H t B) j) := by
  have h := heard_roll (t:=t) hj
  cases j with
  | zero =>
    refine .step .flag (.step .flag (.step .fence ?_))
    refine .step (consume (u:=0) N U hj (by decide) (h 0 (by decide)).1 (h 0 (by decide)).2) ?_
    refine .step (consume (u:=1) N U hj (by decide) (h 1 (by decide)).1 (h 1 (by decide)).2) ?_
    refine .step .fence (.step (.role trivial (.named (h 2 (by decide)).1 (h 2 (by decide)).2)) ?_)
    exact tail_guide hj
  | succ j =>
    simp only [turn,moreBlock,Nat.zero_add]
    refine .step .flag (.step .fence ?_)
    refine .step (consume (u:=0) N U hj (by decide) (h 0 (by decide)).1 (h 0 (by decide)).2) ?_
    refine .step (consume (u:=1) N U hj (by decide) (h 1 (by decide)).1 (h 1 (by decide)).2) ?_
    refine .step (scale_rule hj) (.step .fence ?_)
    refine .step (.role trivial (.named (h 2 (by decide)).1 (h 2 (by decide)).2)) ?_
    exact tail_guide hj

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.turn_guide
