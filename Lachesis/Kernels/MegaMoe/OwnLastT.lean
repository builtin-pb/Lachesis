import Kernels.MegaMoe.OwnLate
import Kernels.MegaMoe.OwnFull
import Kernels.MegaMoe.Out

/-! # The last copy's lines: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- The place in the block's memory of a warp's row, in the slot `s`. -/
def lastAt (w s : Nat) : Nat := 32768 * s + 4096 * (w - 8)
/-- The barrier of slot `s` of warp `w`. -/
def lastMb (w s : Nat) : Nat := 205776 + 8 * (2 * (w - 8) + s)
/-- The loads of the last copy, with where in its row each begins. -/
def lastLd : List (Nat × Nat) := [(5632, 0), (5653, 512), (5674, 1024), (5695, 1536), (5716, 2048), (5737, 2560), (5758, 3072), (5779, 3584)]

theorem last_in : ∃ dst src n q, line 5507 = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false) ∧ isAt 5507 dst [160417] (fun w r _ σ => sa r (lastAt w (σ 160417))) = true ∧ isAt 5507 q [160417] (fun w r _ σ => sa r (lastMb w (σ 160417))) = true := ⟨_, _, _, _, rfl, by decide +kernel, by decide +kernel⟩
theorem last_arrL : ∃ x a n tx, line 5508 = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x a n tx) ∧ isAt 5508 a [160417] (fun w r _ σ => sa r (lastMb w (σ 160417))) = true ∧ isAt 5508 n [] (fun _ _ _ _ => 1) = true ∧ isAt 5508 tx [] (fun _ _ _ _ => 4096) = true := ⟨_, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem last_waitL : ∃ x a q body p0 pos hint, line 5626 = (none, .waitLoop .acquire .cta x a .parity q body p0 pos hint) ∧ isAt 5626 a [162016] (fun w r _ σ => sa r (lastMb w (σ 162016))) = true ∧ isAt 5626 q [162017] (fun _ _ _ σ => σ 162017) = true := ⟨_, _, _, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩
theorem last_role : ((List.range 442).all fun j => Nat.beq (roleAt (5431 + j) % 2 ^ 16) 0 && Nat.ble (roleAt (5431 + j)) (2 ^ 32)) = true := by decide +kernel
theorem last_sole : soleOk 5486 5507 = true ∧ straightOk 5486 5507 = true ∧ soleOk 5486 5508 = true ∧ straightOk 5486 5508 = true ∧ together 5486 = true ∧ syncLs [5509] = true ∧ flat 5507 5509 = true ∧ flat 5508 5509 = true := by decide +kernel
theorem tail_dom : domOk 5509 [(5510, 5514)] = true ∧ headOf 5801 = 5620 ∧ headOf 5626 = 5620 := by decide +kernel
theorem k5486 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5487, 0), (5487, 5510, 1), (5510, 5872, 0)]) [(5486, 1), (5509, -1)] q = true := tab_ok (by decide +kernel)
end Lachesis.MegaMoe
