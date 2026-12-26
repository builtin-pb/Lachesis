import Kernels.MegaMoe.StageO
import Kernels.MegaMoe.StageC
import Kernels.MegaMoe.OwnFoot

/-! # Where in the stages the matrix unit reads -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Where a stage begins, by the kind of what fills it (`fullL`): 3 the tokens, 4 their scales, 5 the weights, 6 theirs. -/
def stOff (j s : Nat) : Nat := bif Nat.beq j 3 then 37888 + 15360 * s else bif Nat.beq j 4 then 196608 + 1024 * s else bif Nat.beq j 5 then 114688 + 16384 * s else 201728 + 512 * s
/-- Its bytes. -/
def stLen (j : Nat) : Nat := bif Nat.beq j 3 then 15360 else bif Nat.beq j 4 then 1024 else bif Nat.beq j 5 then 16384 else 512

/-- The matrix unit's copies of scales and its products, in the first and in the second of a turn's two steps. -/
def takeL : List (Nat × Nat) := [(2155, 0), (2161, 0), (2170, 0), (2177, 0), (2184, 0), (2190, 0), (2196, 0), (2254, 1), (2260, 1), (2269, 1), (2275, 1), (2281, 1), (2287, 1), (2293, 1)]

/-- Whether a term rests on the number of the turn's first stage. -/
def onTurn (p : Nat) (t : Term) : Bool := (varsOf (loosen (expand (maps p t) p 40 t) []).1 []).any (Nat.beq 132000)
def cpV (i : Nat) : Nat := (1024 + 196608 + 512 * i) / 16 + 70403103916032
def rowV (lo : Nat) (q : Nat) : Nat := cat 32 1073758272 ((1024 + lo + 32 * q) / 16)
/-- The operands of these lines name the stage of the step. -/
def takeOk (x : Nat × Nat) : Bool := Nat.ble 24 x.1 && match line x.1 with
  | (none, .tcCp sh _ _ b) => decide (sh = .s32x128b) && (rd (bankAt x.1) b).any fun t => onTurn x.1 t && tryAt x.1 t fun w r _ σ v => Nat.beq r 0 && Nat.beq w 6 &&
      let s := (σ 132000 + x.2) % 5
      bif Nat.beq x.1 2170 || Nat.beq x.1 2269 then Nat.beq v (cpV (10 + s)) else Nat.beq v (cpV (2 * s)) || Nat.beq v (cpV (2 * s + 1))
  | (none, .mma kd a o y aT b i ms (some ((_, oa), (_, ob))) _) => decide (kd = .mxf8f6f4) && Nat.beq o 0 && aT.isNone && ms.isEmpty && Nat.beq oa 0 && Nat.beq ob 0 &&
      ((rd (bankAt x.1) y).any fun t => onTurn x.1 t && tryAt x.1 t fun w r _ σ v => Nat.beq r 0 && Nat.beq w 6 && (List.range 4).any fun q => Nat.beq v (rowV (114688 + 16384 * ((σ 132000 + x.2) % 5)) q)) &&
      ((rd (bankAt x.1) b).any fun t => onTurn x.1 t && tryAt x.1 t fun _ _ _ σ v => (List.range 4).any fun q => Nat.beq v (rowV (37888 + 15360 * ((σ 132000 + x.2) % 5)) q)) &&
      (rd (bankAt x.1) i).any fun t => only 16708 t && (List.range 240).all fun h => (IDesc.scaled (t.eval fun _ => h + 1)).any fun z => Nat.beq z.1.n ((h + 1 + 15) / 16 * 16)
  | _ => false
theorem takes_ok : (takeL.all takeOk) = true := by decide +kernel

/-- Row `r` of a matrix at place `lo` lies in its 128 bytes; a copy's words in its 512. -/
def rowAtOk (lo m : Nat) : Bool := (List.range 4).all fun k => (Desc.of (rowV lo k)).any fun dc => (List.range m).all fun r => (List.range 32).all fun q => Nat.ble (1024 + lo + 128 * r) (dc.address false 1 r q) && Nat.blt (dc.address false 1 r q) (1024 + lo + 128 * r + 128)
theorem stage_rows : ((List.range 5).all fun s => rowAtOk (114688 + 16384 * s) 128 && rowAtOk (37888 + 15360 * s) 120) = true := by decide +kernel
theorem stage_cps : ((List.range 15).all fun i => (Desc.of (cpV i)).any fun dc => CpShape.s32x128b.words.all fun (r, j) => Nat.ble (1024 + 196608 + 512 * i) (dc.address false 4 r j) && Nat.ble (dc.address false 4 r j + 4) (1024 + 196608 + 512 * i + 512)) = true := by decide +kernel
end Lachesis.MegaMoe
