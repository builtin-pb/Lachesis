import Kernels.TopK.M8

/-! # A row's scores, one by one -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The key of score `i` of row `ρ`. -/
noncomputable def ske (k : KLaunch) (d : KDecoded) (ρ i : Nat) : Nat := tk (sco k d ρ i * 65536)
theorem tk_lt (v : Nat) : tk v < 2 ^ 32 := by
  unfold tk; rw [a_sel]
  split
  · simp only [AluOp.apply]; have : v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); omega
  · exact or_lt
theorem half1 {x : Nat} (hx : x < 65536) : AluOp.apply (.shl 32) [x, 16] = x * 65536 := by
  rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega

end Lachesis.TopK
