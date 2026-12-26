import Kernels.Gemm.MultBase

/-! # Small facts for the opening -/

namespace Lachesis.Gemm
open Front Flow

variable {x v r r' o : Nat} {p : Prop} [Decidable p]

theorem indOr0 : AluOp.apply (.or 1) [ind p, 0] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem indOr1 : AluOp.apply (.or 1) [ind p, 1] = 1 := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem indAnd0 : AluOp.apply (.and 1) [ind p, 0] = 0 := by by_cases h : p <;> simp [ind, h] <;> rfl
theorem indAnd1 : AluOp.apply (.and 1) [ind p, 1] = ind p := by by_cases h : p <;> simp [ind, h] <;> rfl
/-- The rank of a block's mate. -/
theorem mate_xor (hr : r < 4) : AluOp.apply (.xor 32) [r, 1] = mate r := by
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals rfl
/-- The way from a block's window to its mate's. -/
theorem subTo (hr : r < 4) (hr' : r' < 4) (ho : o < 2 ^ 20) (h : (r' * 2 ^ 24 + 2 ^ 32 - r * 2 ^ 24) % 2 ^ 32 = v) : AluOp.apply (.sub 32) [adr r' o, adr r o] = v := by
  subst h; rw [a_sub, adr_eq, adr_eq]; unfold ofInt; omega
theorem bitOff (h : x < 2) : AluOp.apply (.and 32) [x, 4294967294] = 0 := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  all_goals rfl
theorem shlLit {w j P : Nat} (hP : 2 ^ Nat.min (j % 2 ^ 32) w = P) (h : x * P % 2 ^ w = v) : AluOp.apply (.shl w) [x, j] = v := (a_shl hP).trans h

end Lachesis.Gemm
