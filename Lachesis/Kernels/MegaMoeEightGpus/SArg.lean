import Kernels.MegaMoeEightGpus.SDef

/-! # The shared lines' other operands -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem held3353 : heldOk 3353 [(3354, 5767), (6492, 6502)] at3353 = true := by decide +kernel
theorem maps_ok : (mapLs.all mapOk) = true := by decide +kernel
theorem sHeld_ok : (sHeld.all sHeldOk) = true := by decide +kernel
/-- The counts of arrivals and of new barriers, and that a remote store and its barrier are in one window. -/
def sArgOk (p : Nat) : Bool := match line p with
  | (g, .arrive _ _ _ _ b _) | (g, .mbInit _ b) => g.isNone && (rd (bankAt p) b).any fun t => Nat.ble 24 p && tryAt p t fun _ _ _ _ v => (mbCount (v % 2 ^ 32)).isSome
  | (g, .stAsync _ a _ b) => g.isNone && match rd (bankAt p) a, rd (bankAt p) b with
    | some a, some b => Nat.ble 24 p && tryAt p (.binary (.xor 32) (.binary (.shr 32 false) a (.lit 24)) (.binary (.shr 32 false) b (.lit 24))) fun _ _ _ _ v => Nat.beq v 0
    | _, _ => false
  | (g, i) => (taps i).isEmpty || g.isNone
theorem sArgs_ok : ((List.range len).all sArgOk) = true := by decide +kernel

/-- The epilogue's warps are 8 to 15. -/
theorem late_role : ((List.range' 3274 3209).all fun p => Nat.beq (roleAt p % 2 ^ 16) 0) = true := by decide +kernel
/-- A wait on a barrier polls until its phase is done, and does nothing else. -/
theorem wait_form : ((List.range len).all fun p => match (line p).2 with | .waitLoop _ _ x _ _ _ body x' pos _ => body.isEmpty && Nat.beq x x' && !pos | _ => true) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
