import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: line by line, which byte a lane touches

Eight kinds of line: 0 stores a largest magnitude, 1 loads the neighbour warp's; 2 stores scales, 3 loads them; 5 stores rows of the first matrix's results, 7 copies them out; 6 stores rows of the second's, 4 loads them. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines, each with its kind and its number among those of one round. -/
def useL : List (Nat × Nat × Nat) := [(3613, 0, 0), (3706, 0, 1), (3806, 0, 2), (3899, 0, 3), (3904, 1, 0), (3929, 5, 0), (3932, 2, 0), (3933, 2, 1), (3935, 1, 1), (3960, 5, 1), (3962, 2, 2), (3963, 2, 3), (3965, 1, 2), (3990, 5, 2), (3992, 2, 4), (3993, 2, 5), (3995, 1, 3), (4020, 5, 3), (4022, 2, 6), (4023, 2, 7), (4041, 7, 0), (4048, 3, 0), (4162, 0, 0), (4255, 0, 1), (4355, 0, 2), (4448, 0, 3), (4453, 1, 0), (4478, 5, 4), (4480, 2, 0), (4481, 2, 1), (4483, 1, 1), (4508, 5, 5), (4510, 2, 2), (4511, 2, 3), (4513, 1, 2), (4538, 5, 6), (4540, 2, 4), (4541, 2, 5), (4543, 1, 3), (4568, 5, 7), (4570, 2, 6), (4571, 2, 7), (4582, 3, 0), (4601, 7, 1), (4710, 0, 0), (4803, 0, 1), (4903, 0, 2), (5000, 0, 3), (5005, 1, 0), (5030, 5, 0), (5032, 2, 0), (5033, 2, 1), (5035, 1, 1), (5060, 5, 1), (5062, 2, 2), (5063, 2, 3), (5065, 1, 2), (5090, 5, 2), (5092, 2, 4), (5093, 2, 5), (5095, 1, 3), (5120, 5, 3), (5122, 2, 6), (5123, 2, 7), (5134, 3, 0), (5153, 7, 0), (5285, 6, 0), (5297, 6, 1), (5309, 6, 2), (5321, 6, 3), (5333, 4, 0), (5351, 4, 1), (5369, 4, 2), (5386, 4, 3), (5468, 6, 0), (5480, 6, 1), (5492, 6, 2), (5504, 6, 3), (5514, 4, 0), (5532, 4, 1), (5550, 4, 2), (5568, 4, 3), (5650, 6, 0), (5662, 6, 1), (5674, 6, 2), (5690, 6, 3), (5700, 4, 0), (5718, 4, 1), (5736, 4, 2), (5754, 4, 3)]
/-- How many accesses the line has, and the bytes of each. -/
def num (kd : Nat) : Nat := [2, 2, 1, 1, 4, 4, 8, 0].getD kd 0
def wid (kd : Nat) : Nat := [4, 4, 1, 2, 4, 1, 2, 0].getD kd 0
/-- The kinds that store. -/
def puts (kd : Nat) : Bool := Nat.beq kd 0 || Nat.beq kd 2 || Nat.beq kd 5 || Nat.beq kd 6
/-- Where a transposed store finds the rows of lane `q`: of the first matrix's results, and of the second's. -/
def row5 (w q r : Nat) : Nat := 30720 + 4096 * ((w - 8) / 4) + 512 * r + (16 * (w % 4 ^^^ (q / 2)) + 64 * q)
def row6 (w q r : Nat) : Nat := 30720 + 1024 * r + (8192 * ((w - 8) / 4) + ((4096 * (w % 4 / 2)) ||| (128 * (q % 8))) + 16 * ((4 * (w % 2) + q / 8) ^^^ (q % 8)))
/-- The first byte of access `n` of a line of kind `kd`, number `r`, for warp `w` and lane `l`. -/
def plc (kd r w l n : Nat) : Nat := match kd with
  | 0 => 227328 + 128 * w + 32 * r + 8 * l + 4 * n
  | 1 => 227328 + 128 * (8 + ((w - 8) ^^^ 1)) + 32 * r + 8 * (l % 4) + 4 * n
  | 2 => 38912 + 64 * ((w - 8) / 4) + w % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2)
  | 3 => 38912 + 64 * ((w - 8) / 4) + 2 * l
  | 4 => 30720 + 1024 * r + (8192 * ((w - 8) / 4) + ((16 * (((2 * (w % 4) + l / 16) ^^^ l) % 8)) ||| (4096 * (l % 16 / 8))) + 128 * (2 * (w % 4) + l / 16)) + 4 * n
  | 5 => row5 w (2 * (l % 4) + n % 2) r + (l / 4 + 8 * (n / 2))
  | 6 => row6 w (8 * (n / 2) + (2 * (l % 4) + n % 2)) r + 2 * (l / 4)
  | _ => 0
/-- Which lanes come to a line that stores: lanes 0 to 3, and for scales of the two even warps of a half. -/
def comes (kd w l : Nat) : Bool := match kd with
  | 0 => Nat.blt l 4
  | 2 => Nat.blt l 4 && Nat.beq (w % 2) 0
  | _ => true

/-! ## The operands -/

def opOk (x : Nat × Nat × Nat) : Bool := Nat.ble 24 x.1 && match x.2.1, line x.1 with
  | 0, (none, .st .weak (.sp .shared) 4 a xs) => Nat.beq xs.length 2 && isAt x.1 a [] (fun w r l _ => sa r (plc 0 x.2.2 w l 0))
  | 1, (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 2 && isAt x.1 a [] (fun w r l _ => sa r (plc 1 x.2.2 w l 0))
  | 2, (none, .st .weak (.sp .shared) 1 a xs) => Nat.beq xs.length 1 && isAt x.1 a [] (fun w r l _ => sa r (plc 2 x.2.2 w l 0))
  | 3, (none, .ld .weak (.sp .shared) 2 ds a) => Nat.beq ds.length 1 && isAt x.1 a [] (fun w r l _ => sa r (plc 3 x.2.2 w l 0))
  | 4, (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 4 && within [(3354, 5767), (6492, 6502)] x.1 && (rd (bankAt x.1) a).any fun t => only (ans 3353 0) t && (List.range 8).all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Nat.beq (t.eval fun _ => at2835 (8 + w) r l) (sa r (plc 4 x.2.2 (8 + w) l 0))
  | 5, (none, .stmatrix 1 true a xs) => Nat.beq xs.length 1 && isAt x.1 a [] (fun w r l _ => sa r (row5 w l x.2.2))
  | 6, (none, .stmatrix 2 true a xs) => Nat.beq xs.length 4 && within [(3340, 5767), (6492, 6502)] x.1 && (rd (bankAt x.1) a).any fun t => only (ans 3339 0) t && (List.range 8).all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Nat.beq (t.eval fun _ => at2818 (8 + w) r l) (sa r (row6 (8 + w) l x.2.2))
  | 7, (none, .cpBulk (.sp .global) (.sp .shared) _ a (.tile [_]) none none false) => isAt x.1 a [] (fun w r _ _ => sa r (30720 + 4096 * ((w - 8) / 4) + 2048 * x.2.2))
  | _, _ => false
/-- All lines of the two regions, and all transposed stores, are here. -/
def inUse (p : Nat) : Bool := useL.any fun x => Nat.beq x.1 p
theorem uses_lists : (ampSt.all fun x => inUse x.1) = true ∧ (ampLd.all fun x => inUse x.1) = true ∧ (scaSt.all fun x => inUse x.1) = true ∧ (scaLd.all inUse) = true ∧ (outLd.all fun x => inUse x.1) = true ∧ (rowCp.all inUse) = true := by decide +kernel
def isStm : Instr Nat → Bool | .stmatrix .. => true | _ => false
theorem uses_stm : ((List.range len).all fun p => !isStm (line p).2 || inUse p) = true := by decide +kernel
/-- A line's place in its task: stores before a barrier of even number for magnitudes and rows of the second matrix, of odd number for the others; what reads comes one later. -/
theorem uses_seg : (useL.all fun x => match tab segT x.1 with
  | some a => decide (0 ≤ a) && (if Nat.ble x.2.1 3 || Nat.beq x.2.1 5 || Nat.beq x.2.1 7 then within path1 x.1 else within path2 x.1) &&
      decide (a % 2 = if [1, 2, 4, 5].any (Nat.beq x.2.1) then 1 else 0) && !inB wgLs x.1 && !inB (barLs 2) x.1 && (puts x.2.1 || decide (0 < a)) && (!(Nat.beq x.2.1 7) || decide (x.2.2 = (a.toNat / 2 + 1) % 2 ∧ (a = 2 ∨ a = 4 ∨ a = 6))) &&
      (!(Nat.beq x.2.1 5) || decide (x.2.2 / 4 = (a.toNat / 2) % 2))
  | none => false) = true := by decide +kernel

end Lachesis.MegaMoeEightGpus.Epi
