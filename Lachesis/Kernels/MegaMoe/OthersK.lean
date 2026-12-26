import Kernels.MegaMoe.OthersG
import Kernels.MegaMoe.OthersT
import Kernels.MegaMoe.Places

/-! # The ways that a block's threads do not go -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- How often thread 0 of a block has been at line 1132, by line. -/
def x1132 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 876, 0), (891, 1133, 0), (1133, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
theorem t1132 : tabX 3 [(1129, 1138)] x1132 [(1132, 1)] = true ∧ tabX 3 (blkWays 0) d1127 [(1127, 1)] = true ∧ tabX 3 (blkWays 1) d1127 [(1127, 1)] = true ∧ tabX 3 (blkWays 17) d1127 [(1127, 1)] = true := by decide +kernel
theorem line579 : line 579 = (some (440, true), .bra 852) ∧ look (bankAt 579) 440 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) := by decide +kernel
theorem line853 : line 853 = (some (645, true), .bra 1013) ∧ look (bankAt 853) 645 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 16)) ∧ headOf 867 = 852 ∧ domOk 852 [(853, 1013)] = true ∧ (cutOf 852).isSome ∧ predT 852 = [579] := by decide +kernel
theorem line1142 : line 1142 = (some (846, true), .bra 5923) ∧ look (bankAt 1142) 846 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) := by decide +kernel
theorem line1129 : line 1129 = (some (837, true), .bra 1138) ∧ look (bankAt 1129) 837 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 1)) (.lit 0)) := by decide +kernel

namespace World
/-- What a thread has done, it had a step for. -/
theorem done_step (hi : i < (W.runs t).length) (hd : W.Done t i) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have hr := List.getElem?_eq_getElem hi
  have hf := fine_all (told_all_right W) hr hd
  rcases (W.nx hr).next with h | h
  · exact h
  · rw [h.fail] at hf; cases hf

theorem blk_num (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := (tid_num hi).2

/-- The ways that a thread of block `c` does not go. -/
theorem shun_blk (t : Thread k) : W.Shuns t (blkWays t.1) := by
  have hc := W.set.cta t
  have e1 : ∀ i ≤ (W.runs t).length, (Term.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)).eval (W.ρ t i) = if t.1.val = 0 then 0 else 1 := fun i hi => by
    simp only [Term.eval, op_mov, op_ne, blk_num hi]
    by_cases h : t.1.val = 0
    · rw [h]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right h]
  have e2 : ∀ i ≤ (W.runs t).length, (Term.binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 16)).eval (W.ρ t i) = if t.1.val ≤ 16 then 0 else 1 := fun i hi => by
    simp only [Term.eval, op_mov, op_gt, blk_num hi]
    by_cases h : t.1.val ≤ 16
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
theorem ways1 (h : 1 ≤ t.1.val ∧ t.1.val ≤ 16) : W.Shuns t (blkWays 1) := by
  have := shun_blk (W := W) t
  unfold blkWays at this ⊢
  rw [ite_eq_right (by omega), ite_eq_left h.2] at this
  rwa [ite_eq_right (by decide), ite_eq_left (by decide)]
theorem ways2 (h : 17 ≤ t.1.val) : W.Shuns t (blkWays 17) := by
  have := shun_blk (W := W) t
  unfold blkWays at this ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
  rwa [ite_eq_right (by decide), ite_eq_right (by decide)]
end World
end Lachesis.MegaMoe
