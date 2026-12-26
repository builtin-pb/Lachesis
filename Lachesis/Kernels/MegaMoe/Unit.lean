import Kernels.MegaMoe.Bytes

/-! # The matrix unit's lines: what their descriptors name -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The addresses of `m` rows of a matrix, 32 elements each, from the start of the block's window: all in shared memory. -/
def rowsIn (v m : Nat) : Bool := match Desc.of v with
  | some dc => (List.range m).all fun r => (List.range 32).all fun q => Nat.ble 1024 (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + smBytes)
  | none => false
/-- The first matrix's descriptors, by slot and by the quarter of a row; and the second's. -/
def aVals : List Nat := (List.range 5).flatMap fun s => (List.range 4).map fun q => cat 32 1073758272 ((1024 + 114688 + 16384 * s + 32 * q) / 16)
def bVals : List Nat := (List.range 5).flatMap fun s => (List.range 4).map fun q => cat 32 1073758272 ((1024 + 37888 + 15360 * s + 32 * q) / 16)
theorem rows_in_sm : ((aVals ++ bVals).all fun v => rowsIn v 128) = true := by decide +kernel

/-- The words of a copy of scales. -/
def cpIn (v : Nat) : Bool := match Desc.of v with
  | some dc => CpShape.s32x128b.words.all fun (r, j) => Nat.ble 1024 (dc.address false 4 r j) && Nat.ble (dc.address false 4 r j + 4) (1024 + smBytes) && Nat.beq (dc.address false 4 r j % 4) 0
  | none => false
def cpVals : List Nat := (List.range 15).map fun s => (1024 + 196608 + 512 * s) / 16 + 70403103916032
theorem cps_in : (cpVals.all cpIn) = true := by decide +kernel

/-- The instruction's descriptor for `h` rows of the second matrix. -/
def isInst (x : Nat) : Bool := match IDesc.scaled x with
  | some (q, code, a, b) => Nat.beq q.atype 0 && Nat.beq q.btype 0 && !q.transA && !q.transB && Nat.beq q.m 256 && !q.sat && Nat.beq q.dtype 1 && Nat.beq code 1 && Nat.blt a 4 && Nat.blt b 4 && Nat.ble 16 q.n && Nat.ble q.n 240 && Nat.beq (q.n % 16) 0
  | none => false

def unitOk (p : Nat) : Bool := match line p with
  | (g, .tcCp sh a o b) => g.isNone && Nat.ble 24 p && decide (sh = .s32x128b) && Nat.beq o 0 && ((rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.beq v 480 || Nat.beq v 484 || Nat.beq v 488) && (rd (bankAt p) b).any fun t => tryAt p t fun _ _ _ _ v => cpVals.any (Nat.beq v)
  | (g, .mma kd a o x aT b i ms sc en) => g.isNone && Nat.ble 24 p && decide (kd = .mxf8f6f4) && Nat.beq o 0 && aT.isNone && ms.isEmpty && ((rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.beq v 0 || Nat.beq v 240) &&
      ((rd (bankAt p) x).any fun t => tryAt p t fun _ _ _ _ v => aVals.any (Nat.beq v)) && ((rd (bankAt p) b).any fun t => tryAt p t fun _ _ _ _ v => bVals.any (Nat.beq v)) &&
      ((rd (bankAt p) i).any fun t => only 16708 t && (List.range 240).all fun h => isInst (t.eval fun _ => h + 1)) && (match sc with
        | some ((sa, oa), (sb, ob)) => Nat.beq oa 0 && Nat.beq ob 0 && ((rd (bankAt p) sa).any fun t => sameT (strip t) (.lit 488)) && (rd (bankAt p) sb).any fun t => sameT (strip t) (.lit 480)
        | none => false)
  | _ => true
end Lachesis.MegaMoe
