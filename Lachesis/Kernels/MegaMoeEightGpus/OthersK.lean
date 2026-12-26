import Kernels.MegaMoeEightGpus.OthersP

/-! # The ways that a block's threads do not go -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- How often thread 0 of a block has been at line 1049, by line. -/
def x1132 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 188, 0), (277, 283, 0), (284, 860, 0), (875, 1050, 0), (1050, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
theorem t1132 : tabX 3 [(1046, 1051)] x1132 [(1049, 1)] = true ∧ tabX 3 (blkWays 0) d1127 [(1044, 1)] = true ∧ tabX 3 (blkWays 1) d1127 [(1044, 1)] = true ∧ tabX 3 (blkWays 49) d1127 [(1044, 1)] = true := by decide +kernel
theorem line579 : line 786 = (some (603, true), .bra 829) ∧ look (bankAt 786) 603 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) := by decide +kernel
theorem line853 : line 830 = (some (622, true), .bra 972) ∧ look (bankAt 830) 622 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 48)) ∧ headOf 851 = 829 ∧ domOk 829 [(830, 853)] = true ∧ (cutOf 829).isSome ∧ predT 829 = [786] := by decide +kernel
theorem line1142 : line 1055 = (some (784, true), .bra 6486) ∧ look (bankAt 1055) 784 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) := by decide +kernel
theorem line1129 : line 1046 = (some (777, true), .bra 1051) ∧ look (bankAt 1046) 777 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 1)) (.lit 0)) := by decide +kernel

namespace World
theorem blk_num (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := (tid_num hi).2

/-- The ways that a thread of block `c` does not go. -/
theorem shun_blk (t : Thread k) : W.Shuns t (blkWays t.1) := by
  have hc := W.set.cta t
  have e1 : ∀ i ≤ (W.runs t).length, (Term.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)).eval (W.ρ t i) = if t.1.val = 0 then 0 else 1 := fun i hi => by
    simp only [Term.eval, op_mov, op_ne, blk_num hi]
    by_cases h : t.1.val = 0
    · rw [h]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right h]
  have e2 : ∀ i ≤ (W.runs t).length, (Term.binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 48)).eval (W.ρ t i) = if t.1.val ≤ 48 then 0 else 1 := fun i hi => by
    simp only [Term.eval, op_mov, op_gt, blk_num hi]
    by_cases h : t.1.val ≤ 48
    · rw [ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_left (by omega), ite_eq_right h]
  unfold blkWays
  split
  · rename_i h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact shun_br line579.1 line579.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_left h]) (by decide)
    · exact shun_br line853.1 line853.2.1 (fun i h1 _ _ => by rw [e2 i h1.le, ite_eq_left (by omega)]) (by decide)
    · exact shun_br line1142.1 line1142.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_left h]) (by decide)
  · rename_i h
    split
    · rename_i h16
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact shun_on line579.1 line579.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_right h]; decide) (by decide)
      · exact shun_br line853.1 line853.2.1 (fun i h1 _ _ => by rw [e2 i h1.le, ite_eq_left h16]) (by decide)
      · exact shun_on line1142.1 line1142.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_right h]; decide) (by decide)
    · rename_i h16
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact shun_on line579.1 line579.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_right h]; decide) (by decide)
      · exact shun_on line853.1 line853.2.1 (fun i h1 _ _ => by rw [e2 i h1.le, ite_eq_right h16]; decide) (by decide)
      · exact shun_on line1142.1 line1142.2 (fun i h1 _ _ => by rw [e1 i h1.le, ite_eq_right h]; decide) (by decide)
theorem ways0 (h : t.1.val = 0) : W.Shuns t (blkWays 0) := by have := shun_blk (W := W) t; rwa [h] at this
theorem ways1 (h : 1 ≤ t.1.val ∧ t.1.val ≤ 48) : W.Shuns t (blkWays 1) := by
  have := shun_blk (W := W) t
  unfold blkWays at this ⊢
  rw [ite_eq_right (by omega), ite_eq_left h.2] at this
  rwa [ite_eq_right (by decide), ite_eq_left (by decide)]
theorem ways2 (h : 49 ≤ t.1.val) : W.Shuns t (blkWays 49) := by
  have := shun_blk (W := W) t
  unfold blkWays at this ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
  rwa [ite_eq_right (by decide), ite_eq_right (by decide)]
end World
end Lachesis.MegaMoeEightGpus
