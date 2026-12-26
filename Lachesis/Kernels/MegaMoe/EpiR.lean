import Kernels.MegaMoe.EpiT
import Kernels.MegaMoe.Epi2

/-! # The epilogue's shared memory: line by line, which byte a lane touches

Eight kinds of line: 0 stores a largest magnitude, 1 loads the neighbour warp's; 2 stores scales, 3 loads them; 5 stores rows of the first matrix's results, 7 copies them out; 6 stores rows of the second's, 4 loads them. -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines, each with its kind and its number among those of one round. -/
def useL : List (Nat × Nat × Nat) := [(3081, 0, 0), (3160, 0, 1), (3252, 0, 2), (3331, 0, 3), (3423, 0, 4), (3428, 1, 0), (3453, 5, 0), (3456, 2, 0), (3457, 2, 1), (3459, 1, 1), (3484, 5, 1), (3486, 2, 2), (3487, 2, 3), (3489, 1, 2), (3514, 5, 2), (3516, 2, 4), (3517, 2, 5), (3519, 1, 3), (3544, 5, 3), (3546, 2, 6), (3547, 2, 7), (3549, 1, 4), (3574, 5, 4), (3576, 2, 8), (3577, 2, 9), (3598, 3, 0), (3622, 7, 0), (3717, 0, 0), (3796, 0, 1), (3888, 0, 2), (3973, 0, 3), (4059, 0, 4), (4064, 1, 0), (4089, 5, 5), (4091, 2, 0), (4092, 2, 1), (4094, 1, 1), (4119, 5, 6), (4121, 2, 2), (4122, 2, 3), (4124, 1, 2), (4149, 5, 7), (4151, 2, 4), (4152, 2, 5), (4154, 1, 3), (4179, 5, 8), (4181, 2, 6), (4182, 2, 7), (4184, 1, 4), (4209, 5, 9), (4211, 2, 8), (4212, 2, 9), (4234, 3, 0), (4257, 7, 1), (4352, 0, 0), (4431, 0, 1), (4529, 0, 2), (4608, 0, 3), (4698, 0, 4), (4703, 1, 0), (4728, 5, 0), (4730, 2, 0), (4731, 2, 1), (4733, 1, 1), (4758, 5, 1), (4760, 2, 2), (4761, 2, 3), (4763, 1, 2), (4788, 5, 2), (4790, 2, 4), (4791, 2, 5), (4793, 1, 3), (4818, 5, 3), (4820, 2, 6), (4821, 2, 7), (4823, 1, 4), (4848, 5, 4), (4850, 2, 8), (4851, 2, 9), (4873, 3, 0), (4896, 7, 0), (5000, 6, 0), (5012, 6, 1), (5024, 6, 2), (5036, 6, 3), (5048, 6, 4), (5056, 4, 0), (5065, 4, 1), (5074, 4, 2), (5083, 4, 3), (5091, 4, 4), (5147, 6, 0), (5159, 6, 1), (5171, 6, 2), (5183, 6, 3), (5195, 6, 4), (5201, 4, 0), (5210, 4, 1), (5219, 4, 2), (5228, 4, 3), (5237, 4, 4), (5293, 6, 0), (5305, 6, 1), (5317, 6, 2), (5329, 6, 3), (5345, 6, 4), (5351, 4, 0), (5360, 4, 1), (5369, 4, 2), (5378, 4, 3), (5387, 4, 4)]
/-- How many accesses the line has, and the bytes of each. -/
def num (kd : Nat) : Nat := [2, 2, 1, 1, 4, 4, 8, 0].getD kd 0
def wid (kd : Nat) : Nat := [4, 4, 1, 2, 4, 1, 2, 0].getD kd 0
/-- The kinds that store. -/
def puts (kd : Nat) : Bool := Nat.beq kd 0 || Nat.beq kd 2 || Nat.beq kd 5 || Nat.beq kd 6
/-- Where a transposed store finds the rows of lane `q`: of the first matrix's results, and of the second's. -/
def row5 (w q r : Nat) : Nat := 17408 + 5120 * ((w - 8) / 4) + 512 * r + (16 * (w % 4 ^^^ (q / 2)) + 64 * q)
def row6 (w q r : Nat) : Nat := 17408 + 1024 * r + (10240 * ((w - 8) / 4) + ((5120 * (w % 4 / 2)) ||| (128 * (q % 8))) + 16 * ((4 * (w % 2) + q / 8) ^^^ (q % 8)))
/-- The first byte of access `n` of a line of kind `kd`, number `r`, for warp `w` and lane `l`; `x` is a row of scales. -/
def plc (kd r w l x n : Nat) : Nat := match kd with
  | 0 => 203008 + 160 * w + 32 * r + 8 * l + 4 * n
  | 1 => 203008 + 160 * (8 + ((w - 8) ^^^ 1)) + 32 * r + 8 * (l % 4) + 4 * n
  | 2 => 27648 + 80 * ((w - 8) / 4) + w % 4 / 2 + 4 * l + 16 * (r / 2) + 2 * (r % 2)
  | 3 => 27648 + 80 * ((w - 8) / 4) + 2 * x
  | 4 => 17408 + 1024 * r + (10240 * ((w - 8) / 4) + ((16 * (((2 * (w % 4) + l / 16) ^^^ l) % 8)) ||| (5120 * (l % 16 / 8))) + 128 * (2 * (w % 4) + l / 16)) + 4 * n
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
  | 0, (none, .st .weak (.sp .shared) 4 a xs) => Nat.beq xs.length 2 && isAt x.1 a [] (fun w r l _ => sa r (plc 0 x.2.2 w l 0 0))
  | 1, (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 2 && isAt x.1 a [] (fun w r l _ => sa r (plc 1 x.2.2 w l 0 0))
  | 2, (none, .st .weak (.sp .shared) 1 a xs) => Nat.beq xs.length 1 && isAt x.1 a [] (fun w r l _ => sa r (plc 2 x.2.2 w l 0 0))
  | 3, (none, .ld .weak (.sp .shared) 2 ds _) => Nat.beq ds.length 1
  | 4, (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 4 && within [(2836, 5395)] x.1 && (rd (bankAt x.1) a).any fun t => only (ans 2835 0) t && (List.range 8).all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Nat.beq (t.eval fun _ => at2835 (8 + w) r l) (sa r (plc 4 x.2.2 (8 + w) l 0 0))
  | 5, (none, .stmatrix 1 true a xs) => Nat.beq xs.length 1 && isAt x.1 a [] (fun w r l _ => sa r (row5 w l x.2.2))
  | 6, (none, .stmatrix 2 true a xs) => Nat.beq xs.length 4 && within [(2819, 5395)] x.1 && (rd (bankAt x.1) a).any fun t => only (ans 2818 0) t && (List.range 8).all fun w => (List.range 2).all fun r => (List.range 32).all fun l => Nat.beq (t.eval fun _ => at2818 (8 + w) r l) (sa r (row6 (8 + w) l x.2.2))
  | 7, (none, .cpBulk (.sp .global) (.sp .shared) _ a (.tile [_]) none none false) => isAt x.1 a [] (fun w r _ _ => sa r (17408 + 5120 * ((w - 8) / 4) + 2560 * x.2.2))
  | _, _ => false
theorem ops_ok : (useL.all opOk) = true := by decide +kernel
/-- All lines of the two regions, and all transposed stores, are here. -/
def inUse (p : Nat) : Bool := useL.any fun x => Nat.beq x.1 p
theorem uses_lists : (ampSt.all fun x => inUse x.1) = true ∧ (ampLd.all fun x => inUse x.1) = true ∧ (scaSt.all fun x => inUse x.1) = true ∧ (scaLd.all inUse) = true ∧ (outLd.all fun x => inUse x.1) = true ∧ (rowCp.all inUse) = true := by decide +kernel
theorem uses_stm : ((List.range len).all fun p => match (line p).2 with | .stmatrix .. => inUse p | _ => true) = true := by decide +kernel
/-- A line's place in its task: stores before a barrier of even number for magnitudes and rows of the second matrix, of odd number for the others; what reads comes one later. -/
theorem uses_seg : (useL.all fun x => match tab segT x.1 with
  | some a => decide (0 ≤ a) && (if Nat.ble x.2.1 3 || Nat.beq x.2.1 5 || Nat.beq x.2.1 7 then within path1 x.1 else within path2 x.1) &&
      decide (a % 2 = if [1, 2, 4, 5].any (Nat.beq x.2.1) then 1 else 0) && !inB wgLs x.1 && !inB (barLs 2) x.1 && (puts x.2.1 || decide (0 < a)) && (!(Nat.beq x.2.1 7) || decide (x.2.2 = (a.toNat / 2 + 1) % 2 ∧ (a = 2 ∨ a = 4 ∨ a = 6))) &&
      (!(Nat.beq x.2.1 5) || decide (x.2.2 / 5 = (a.toNat / 2) % 2))
  | none => false) = true := by decide +kernel

end Lachesis.MegaMoe.Epi
