import Kernels.FA4Backward.Main.LoadReadStatUse

/-! # The elected lane's two linear copies in each turn -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}
  {w : Told} {d : Ev Place}


namespace Feed

private theorem locate_stat {l : List Act} {pc a p b : Nat} {x : Buffer}
    (el : lane t = leader D t) (hn : n = l.length+1) :
    (l ++ stats D t pc x a p b)[n]? = some (bulk D t x a p b) := by
  rw [hn]
  apply follow_get
  simp only [stats,picked,gate,el,↓reduceIte]
  rfl

theorem stat_get (el : lane t = leader D t) (hw : warp t = 13)
    (hi : i < work D t) (kind : z = .log ∨ z = .dot) :
    (Main.actions D t)[z.sendAt true D t i 1]? =
      some (bulk D t (statBuffer z) (firstTile D t+i) (statBase z) z.ready) := by
  have plain : z ≠ .qt := by rcases kind with rfl|rfl <;> decide
  unfold sendAt pageStart
  simp only [book,sectionNo,ite_eq_right plain,↓reduceIte]
  apply (load_exact D hw).get
  · simp only [loadBook]; omega
  have width : pickWidth D t = 2 := ite_eq_left el
  cases i
  case' zero =>
    change (start D t)[z.send true D t 0 1]? = _
    dsimp only [start]
    rcases kind with rfl|rfl
    case' inl =>
      iterate 10 apply prior_get
      refine locate_stat el ?_
    case' inr =>
      iterate 2 apply prior_get
      refine locate_stat el ?_
  case' succ i =>
    simp only [loadBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),step]
    rcases kind with rfl|rfl
    case' inl =>
      iterate 6 apply prior_get
      refine locate_stat el ?_
    case' inr => refine locate_stat el ?_
  all_goals
    simp only [List.length_append,List.length_nil,List.length_cons,Feed.nFull_eq,ne_eq,reduceCtorEq,not_false_eq_true,and_true,
      Segment.expect_width,Segment.tensor_width,Segment.stats_width,send,slot,loading,
      localWord,width,ite_eq_right hi.ne,Nat.one_ne_zero,Nat.succ_ne_zero,Nat.add_one_ne_zero,↓reduceIte]

private theorem second_in {f g : List Act} {a b : Act} (e : i = f.length) :
    (f ++ (a::b::g))[i+1]? = some b := by
  rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

theorem stat_fence (hw : warp t = 13) (hi : i < work D t) (lo : 0 < i)
    (kind : z = .log ∨ z = .dot) :
    (Main.actions D t)[z.pollAt true D t i+1]? =
      some (fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩) ∧
    z.pollAt true D t i+1 < z.sendAt true D t i 1 := by
  have plain : z ≠ .qt := by rcases kind with rfl|rfl <;> decide
  constructor
  · unfold pollAt pageStart
    simp only [book,sectionNo,ite_eq_right plain,↓reduceIte,Nat.add_assoc]
    apply (load_exact D hw).get
    · simp only [loadBook]; omega
    cases i with
    | zero => omega
    | succ i =>
      simp only [loadBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),step]
      rcases kind with rfl|rfl
      case' inl => iterate 7 apply prior_get
      case' inr => apply prior_get
      all_goals
        apply second_in
        simp only [List.length_append,List.length_nil,List.length_cons,expect,stats,tensor,pick_width,
          slot,loading,ite_eq_right hi.ne,Nat.succ_ne_zero,↓reduceIte]
        omega
  simp only [pollAt,sendAt,send,ne_eq,lo.ne',false_and,Nat.one_ne_zero,↓reduceIte]
  omega

end Feed
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Feed.stat_get
