import Kernels.MegaMoe.GValid

/-! # Shared addresses: what is asked of each line -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

/-- `n` bytes at `v` in the window of rank `r`, or in the pair's, on a multiple of `n`. -/
def inSm (n : Nat) (pair : Bool) (r v : Nat) : Bool := (Nat.beq (v / 2 ^ 24) r || pair && Nat.blt (v / 2 ^ 24) 2) && Nat.ble 1024 (v % 2 ^ 24) && Nat.beq (v % n) 0 && [1, 2, 4, 8, 16].any (Nat.beq n) && Nat.ble (v % 2 ^ 24 + n) (1024 + smBytes)
/-- The lines whose shared address rests on a range, a mapped address or a count. -/
def sByHand : List Nat := [273, 326, 1547, 2096, 2343, 2940, 2983, 3598, 4234, 4623, 4873, 4950, 5056, 5065, 5074, 5083, 5091, 5201, 5210, 5219, 5228, 5237, 5340, 5351, 5360, 5369, 5378, 5387]
def sOk (p : Nat) : Bool := sByHand.any (Nat.beq p) || (taps (line p).2).all fun x => Nat.ble 24 p && (rd (bankAt p) x.src).any fun t => tryAt p t fun _ r _ _ v => inSm x.n x.pair r v
/-- The two counts of phases. -/
def sRange : List Nat := [1547, 2096, 2343, 2940]
def sIvOk (p : Nat) : Bool := (taps (line p).2).all fun x => Nat.beq x.n 8 && (rd (bankAt p) x.src).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any (·.le ⟨2, 1024, 1024 + smBytes - 8, 8, 0⟩)
/-- The epilogue's stores are read where they were written. -/
def sHeld : List Nat := [5056, 5065, 5074, 5083, 5091, 5201, 5210, 5219, 5228, 5237, 5351, 5360, 5369, 5378, 5387]
/-- Where a lane of the epilogue reads back what was stored. -/
def at2835 (w r l : Nat) : Nat := r * 2 ^ 24 + 1024 + 10240 * ((w - 8) / 4) + ((16 * (((2 * (w % 4) + l / 16) ^^^ l) % 8)) ||| (5120 * (l % 16 / 8))) + 128 * (2 * (w % 4) + l / 16)
theorem held2835 : heldOk 2835 [(2836, 5395)] at2835 = true := by decide +kernel
def sHeldOk (p : Nat) : Bool := within [(2836, 5395)] p && (taps (line p).2).all fun x => (rd (bankAt p) x.src).any fun t => only (ans 2835 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => inSm x.n x.pair r (t.eval fun _ => at2835 w r l)
end Lachesis.MegaMoe
