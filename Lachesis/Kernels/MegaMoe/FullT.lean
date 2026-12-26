import Kernels.MegaMoe.Spots

/-! # What the meeting lines' operands are tried for -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Whether an address of 16 bytes is a lane's own and in the shared array. -/
def in16 (r v : Nat) : Bool := Nat.beq (v / 2 ^ 24) r && Nat.ble 1024 (v % 2 ^ 24) && Nat.beq (v % 16) 0 && Nat.ble (v % 2 ^ 24 + 16) (1024 + smBytes)

/-- The loads from Tensor Memory. -/
def tcL : List Nat := [3000, 3001, 3003, 3005, 3171, 3172, 3174, 3176, 3345, 3347, 3636, 3637, 3639, 3641, 3807, 3808, 3810, 3812, 3981, 3983, 4271, 4272, 4274, 4276, 4448, 4449, 4451, 4453, 4616, 4618,
  4992, 4994, 5004, 5006, 5016, 5018, 5028, 5030, 5040, 5042, 5137, 5139, 5151, 5153, 5163, 5165, 5175, 5177, 5187, 5189, 5283, 5285, 5297, 5299, 5309, 5311, 5321, 5323, 5333, 5335]
/-- An address of a warp's own cells: a row of 16 at 0 or 16, and columns for 16 more. -/
def tcOk (p : Nat) : Bool := match line p with
  | (_, .tcLd _ _ _ a _ _) => (rd (bankAt p) a).any fun t => tryAt p t fun w _ _ _ v => Nat.beq (v / 2 ^ 21) (w % 4) && Nat.beq (v / 2 ^ 16 % 16) 0 && Nat.ble (v % 2 ^ 16) 496
  | _ => false

/-- What the lines where a warp meets need of their operands. -/
def fullOk (p : Nat) : Bool := match line p with
  | (_, .bar b n _) => Nat.ble 24 p && ((rd (bankAt p) b).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt (v % 2 ^ 32) 16) && ((rd (bankAt p) n).any fun t => tryAt p t fun _ _ _ _ v => Nat.beq (v % 2 ^ 32 % 32) 0)
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 && Nat.beq xs.length 1 || Nat.beq n 2 && Nat.beq xs.length 4) && Nat.ble 24 p && (((rd (bankAt p) a).any fun t => tryAt p t fun _ r _ _ v => in16 r v) ||
      within [(2819, 5395)] p && (rd (bankAt p) a).any fun t => only (ans 2818 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => in16 r (t.eval fun _ => at2818 w r l))
  | (_, .tcLd sh pk ds a o h) => !pk && Nat.beq ds.length 4 && Nat.beq o 0 && Nat.beq h 0 && decide (sh = .s16x256b) && Nat.ble 24 p && tcL.any (Nat.beq p)
  | (_, .dealloc a n) => Nat.ble 24 p && isAt p a [] (fun _ _ _ _ => 0) && isAt p n [] (fun _ _ _ _ => 512)
  | (_, .cluArrive _) => Nat.beq p 118 || Nat.beq p 240
  | (_, .cluWait) => Nat.beq p 119 || Nat.beq p 241
  | (_, .alloc ..) => Nat.beq p 146
  | _ => true
theorem full_ok : ((List.range len).all fullOk) = true := by decide +kernel

theorem par_lines : ((List.range len).all fun p => match line p with | (_, .ld _ (.sp .param) ..) => [117, 248, 300, 312, 876, 5421, 5427, 5448].any (Nat.beq p) | _ => true) = true := by decide +kernel
end Lachesis.MegaMoe
