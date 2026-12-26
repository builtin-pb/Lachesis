import Kernels.MegaMoeEightGpus.Spots

/-! # What the meeting lines' operands are tried for -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Whether an address of 16 bytes is a lane's own and in the shared array. -/
def in16 (r v : Nat) : Bool := Nat.beq (v / 2 ^ 24) r && Nat.ble 1024 (v % 2 ^ 24) && Nat.beq (v % 16) 0 && Nat.ble (v % 2 ^ 24 + 16) (1024 + smBytes)

/-- The loads from Tensor Memory. -/
def tcL : List Nat := [3518, 3520, 3714, 3716, 4070, 4072, 4263, 4265, 4618, 4620, 4811, 4813, 5277, 5279, 5289, 5291, 5301, 5303, 5313, 5315, 5458, 5460, 5472, 5474, 5484, 5486, 5496, 5498, 5640, 5642, 5654, 5656, 5666, 5668, 5678, 5680]
/-- An address of a warp's own cells: a row of 16 at 0 or 16, and columns for 16 more. -/
def tcOk (p : Nat) : Bool := match line p with
  | (_, .tcLd _ _ _ a _ _) => (rd (bankAt p) a).any fun t => tryAt p t fun w _ _ _ v => Nat.beq (v / 2 ^ 21) (w % 4) && Nat.beq (v / 2 ^ 16 % 16) 0 && Nat.ble (v % 2 ^ 16) 496
  | _ => false

/-- What the lines where a warp meets need of their operands. -/
def fullOk (p : Nat) : Bool := match line p with
  | (_, .bar b n _) => Nat.ble 24 p && Nat.blt p 6503 && ((rd (bankAt p) b).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt (v % 2 ^ 32) 16) && ((rd (bankAt p) n).any fun t => tryAt p t fun _ _ _ _ v => Nat.beq (v % 2 ^ 32 % 32) 0)
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 && Nat.beq xs.length 1 || Nat.beq n 2 && Nat.beq xs.length 4) && Nat.ble 24 p && Nat.blt p 6503 && (((rd (bankAt p) a).any fun t => tryAt p t fun _ r _ _ v => in16 r v) ||
      within [(3340, 5767), (6492, 6502)] p && (rd (bankAt p) a).any fun t => only (ans 3339 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => in16 r (t.eval fun _ => at2818 w r l))
  | (_, .tcLd sh pk ds a o h) => !pk && Nat.ble ds.length 8 && Nat.beq o 0 && Nat.beq h 0 && decide (sh = .s16x256b) && Nat.ble 24 p && Nat.blt p 6503 && tcL.any (Nat.beq p)
  | (_, .dealloc a n) => Nat.ble 24 p && Nat.blt p 6503 && isAt p a [] (fun _ _ _ _ => 0) && isAt p n [] (fun _ _ _ _ => 512)
  | (_, .cluArrive _) => Nat.beq p 118 || Nat.beq p 277
  | (_, .cluWait) => Nat.beq p 119 || Nat.beq p 278
  | (_, .alloc ..) => Nat.beq p 146
  | _ => true
theorem full_ok : ((List.range len).all fullOk) = true := by decide +kernel

/-- The loads of parameters: those from a fixed place, and those of what to add for a rank, by a line's operand. -/
def parLines : List Nat := [117, 286, 323, 444, 860, 1109, 3118, 5207, 5790, 5800, 5830] ++ [352, 389, 426, 476, 642, 1068, 5339, 5357, 5375, 5392, 5520, 5538, 5556, 5574, 5706, 5724, 5742, 5760, 5795]
theorem par_loads : ((List.range len).all fun p => match line p with | (_, .ld _ (.sp .param) ..) => parLines.any (Nat.beq p) | _ => true) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
