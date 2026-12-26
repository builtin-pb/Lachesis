import Kernels.GemmSgl.LoadingBase

/-! # Small facts for the multiplying warp -/

namespace Lachesis.GemmSgl
open Front Flow

variable {x y v r z : Nat}

/-- Where a stage begins, in units of 16 bytes, whichever block it is. -/
theorem stageBase (hr : r < 4) (hz : z < 2 ^ 14) (h : z &&& 16320 = z) : AluOp.apply (.and 32) [r * 2 ^ 20 + z, 16320] = z := by
  have e : (2 ^ 20 * r + z) &&& (2 ^ 20 * 0 + 16320) = 2 ^ 20 * (r &&& 0) + (z &&& 16320) := and_split (by omega) (by decide)
  change ((r * 2 ^ 20 + z) &&& 16320) % 2 ^ 32 = _
  rw [show r * 2 ^ 20 + z = 2 ^ 20 * r + z by omega, show (16320 : Nat) = 2 ^ 20 * 0 + 16320 by omega, e, Nat.and_zero, h]; omega
theorem a_lts (x y : Nat) {w : Nat} : AluOp.apply (.setp .lt w true) [x, y] = ind (toInt w x < toInt w y) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
theorem a_maxs (hx : x < 2 ^ 31) (h1 : 1 ≤ x) : AluOp.apply (.max 32 true) [x, 1] = x := by
  change (if Cmp.on .gt 32 true 1 x then 1 % 2 ^ 32 else x % 2 ^ 32) = x
  have : Cmp.on .gt 32 true 1 x = false := by simp [Cmp.on, Cmp.test, toInt_small hx, toInt_small (show 1 < 2 ^ 31 by decide)]; omega
  rw [this]; simp; omega
/-- A descriptor, from its halves. -/
theorem packD (hx : x < 2 ^ 32) (h : x + 2 ^ 32 * 1073758272 = v) : AluOp.apply (.pack 32) [x, 1073758272] = v := by
  subst h; change cat 32 1073758272 x = _
  unfold cat; omega

theorem bitOff (h : x < 2) : AluOp.apply (.and 32) [x, 4294967294] = 0 := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  all_goals rfl
theorem shlLit {w j P : Nat} (hP : 2 ^ Nat.min (j % 2 ^ 32) w = P) (h : x * P % 2 ^ w = v) : AluOp.apply (.shl w) [x, j] = v := (a_shl hP).trans h

theorem ptrOpd {k : KLaunch} {t : Thread k} {b : Regs} : opd (win t) b (.shared 1408) = some (adr (rk k t.1) ptrAt) := by
  rw [adr_eq]; change some (rk k t.1 * 2 ^ 24 + 1408) = some (rk k t.1 * 2 ^ 24 + 1024 + 384); rw [Nat.add_assoc]

end Lachesis.GemmSgl
