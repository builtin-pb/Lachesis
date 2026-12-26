import Kernels.MegaMoeEightGpus.Unit
import Kernels.MegaMoeEightGpus.Tap

/-! # Where units read the shared array: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A matrix's rows and a copy's scales lie above the places of the first warps and below the barriers. -/
def midA (v m : Nat) : Bool := match Desc.of v with
  | some dc => (List.range m).all fun r => (List.range 32).all fun q => Nat.ble (1024 + 30720) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + 229376)
  | none => false
def midS (v : Nat) : Bool := match Desc.of v with
  | some dc => CpShape.s32x128b.words.all fun (r, j) => Nat.ble (1024 + 30720) (dc.address false 4 r j) && Nat.ble (dc.address false 4 r j + 4) (1024 + 229376)
  | none => false
theorem mids_ok : ((aVals ++ bVals).all fun v => midA v 128) = true ∧ (cpVals.all midS) = true := by decide +kernel

/-- What a bulk copy that reads shared memory reads: one of the rows, or a tile above them. -/
def bulkSrc (p : Nat) : Bool := match line p with
  | (g, .cpBulk _ sw _ src sz _ cm gg) => g.isNone && cm.isNone && !gg && (match sz with | .im2col .. => false | _ => true) && (decide (sw = .sp .global) || decide (sw = .sp .shared) && match sz with
      | .bytes _ => Nat.beq p 757
      | .tile bs => Nat.beq bs.length 1 && Nat.ble 24 p && Nat.blt p 6503 && (rd (bankAt p) src).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble (1024 + 30720) (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + 16384) (1024 + 229376)
      | _ => false)
  | _ => true
theorem bulkSrc_ok : ((List.range len).all bulkSrc) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
