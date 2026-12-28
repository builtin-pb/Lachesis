import Kernels.FA4Backward.Main.ForwardGap

/-! # Every reload requires a new election in the loader warp

The expectation is local on both ranks. It follows a free test
and, during a refill, either the previous full test or the shared
proxy fence. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load
open Load.Feed (pickWidth)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j c k : Nat} {z : Load.Feed}

theorem meter_mono (l : List Act) (le : i ≤ j) : meter l i ≤ meter l j := by
  have eq : l.take j = l.take i ++ (l.take j).drop i := by
    conv => lhs; rw [← List.take_append_drop i (l.take j),List.take_take,Nat.min_eq_left le]
  unfold meter
  rw [eq,List.filterMap_append,List.length_append]
  exact Nat.le_add_right ..

private theorem initial (sw : SameWarp t u) (live : 0 < work D u)
    (qt : z ≠ .qt) (kt : z ≠ .kt) :
    meter (Load.start D t) (z.slot true D t 0) <
      meter (Load.start D u) (z.slot true D u 0 + 2) := by
  simp only [Load.Feed.slot,Load.Feed.loading,↓reduceIte,work_eq D sw.2.1,ite_eq_right live.ne]
  apply Gap.lt
  unfold Load.start
  cases z <;> try contradiction
  case' q => iterate 16 apply Gap.late
  case' g => iterate 9 apply Gap.late
  case' log => iterate 11 apply Gap.late
  case' dot => iterate 3 apply Gap.late
  all_goals apply Gap.stat
  all_goals
    first
    | simp only [List.length_append,List.length_cons,List.length_nil,Load.tensor,Load.expect,
        Load.stats,Load.Feed.pick_width] <;> omega
    | simp only [List.filterMap_append,skip_poll,tensor_points,stats_points,
        expect_points,sw.2.1]

private theorem middle_load (sw : SameWarp t u) (live : i+1 < work D u)
    (qt : z ≠ .qt) (kt : z ≠ .kt) :
    meter (Load.step D t i) (z.slot true D t (i+1)+1) <
      meter (Load.step D u i) (z.slot true D u (i+1) + 3) := by
  simp only [Load.Feed.slot,Load.Feed.loading,↓reduceIte,work_eq D sw.2.1,
    ite_eq_right live.ne,Nat.succ_ne_zero]
  apply Gap.lt
  unfold Load.step
  cases z <;> try contradiction
  case' q => iterate 10 apply Gap.late
  case' g => iterate 5 apply Gap.late
  case' log => iterate 7 apply Gap.late
  case' dot => iterate 1 apply Gap.late
  all_goals apply Gap.refill
  all_goals
    first
    | simp only [List.length_append,List.length_cons,List.length_nil,Load.tensor,Load.expect,
        Load.stats,Load.Feed.pick_width] <;> omega
    | simp only [List.filterMap_append,skip_poll,skip_fixed,tensor_points,stats_points,expect_points]
    | rfl

theorem loading (sw : SameWarp t u) (live : i < work D u) (kt : z ≠ .kt) :
    let shift := if z = .qt ∨ 0 < i then 1 else 0
    meter ((loadBook D t).turn (z.sectionNo (work D t) i)) (z.slot true D t i + shift) <
      meter ((loadBook D u).turn (z.sectionNo (work D u) i)) (z.slot true D u i + shift + 2) := by
  dsimp only
  simp only [loadBook,work_eq D sw.2.1]
  by_cases qt : z = .qt
  · subst z
    simp only [Load.Feed.sectionNo,↓reduceIte,min_eq_left (show i+1 ≤ work D u from live),
      Book.sandwich,Load.Feed.slot,Load.Feed.loading,work_eq D sw.2.1,ite_eq_right live.ne,
      true_or,ite_self]
    apply Gap.lt
    split
    · unfold Load.step
      iterate 12 apply Gap.late
      exact Gap.front rfl
    unfold Load.drain
    iterate 3 apply Gap.late
    exact Gap.front rfl
  simp only [Load.Feed.sectionNo,ite_eq_right qt,qt,false_or]
  cases i with
  | zero => exact initial sw live qt kt
  | succ i =>
    simp only [Book.sandwich,ite_eq_left (show i < work D u-1 from by omega),
      Nat.zero_lt_succ,↓reduceIte]
    exact middle_load sw live qt kt

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.loading
