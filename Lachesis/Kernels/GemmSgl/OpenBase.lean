import Kernels.GemmSgl.MultBase

/-! # Small facts for the opening -/

namespace Lachesis.GemmSgl
open Front Flow

variable {x v r r' o : Nat} {p : Prop} [Decidable p]

theorem indOr0 : AluOp.apply (.or 1) [ind p, 0] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem indOr1 : AluOp.apply (.or 1) [ind p, 1] = 1 := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem and0Ind : AluOp.apply (.and 1) [0, ind p] = 0 := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem and1Ind : AluOp.apply (.and 1) [1, ind p] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
/-- The rank of a block's mate. -/
theorem mate_xor (hr : r < 4) : AluOp.apply (.xor 32) [r, 1] = mate r := by
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals rfl

end Lachesis.GemmSgl
