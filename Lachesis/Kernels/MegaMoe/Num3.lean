import Kernels.MegaMoe.NumJ
import Kernels.MegaMoe.NumE
import Kernels.MegaMoe.EpiM3

/-! # The second epilogue's lines: fifteen pieces of eight rows, by one table -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

/-- **One piece of eight rows** of the second product: which eight of its half; the two loads of Tensor Memory; the first of its four conversions; the transposed store; the load of shared memory; and the store of the results. -/
structure Tail where
  (K ld0 ld1 f stm sld st : Nat)
deriving DecidableEq

def tails : List Tail := [
  ⟨0, 4992, 4994, 4996, 5000, 5056, 5059⟩, ⟨1, 5004, 5006, 5008, 5012, 5065, 5068⟩, ⟨2, 5016, 5018, 5020, 5024, 5074, 5077⟩, ⟨3, 5028, 5030, 5032, 5036, 5083, 5086⟩, ⟨4, 5040, 5042, 5044, 5048, 5091, 5094⟩,
  ⟨5, 5137, 5139, 5143, 5147, 5201, 5204⟩, ⟨6, 5151, 5153, 5155, 5159, 5210, 5213⟩, ⟨7, 5163, 5165, 5167, 5171, 5219, 5222⟩, ⟨8, 5175, 5177, 5179, 5183, 5228, 5231⟩, ⟨9, 5187, 5189, 5191, 5195, 5237, 5240⟩,
  ⟨10, 5283, 5285, 5289, 5293, 5351, 5354⟩, ⟨11, 5297, 5299, 5301, 5305, 5360, 5363⟩, ⟨12, 5309, 5311, 5313, 5317, 5369, 5372⟩, ⟨13, 5321, 5323, 5325, 5329, 5378, 5381⟩, ⟨14, 5333, 5335, 5341, 5345, 5387, 5390⟩]

/-- The load whose registers conversion `j` takes, two of its four. -/
def Tail.ld (g : Tail) (z : Nat) : Nat := if z = 0 then g.ld0 else g.ld1
abbrev narrowO : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
abbrev varT (p n : Nat) : Flow.Term := .var (ans p n)
def regsOk (p : Nat) (xs : List (Src Nat)) (ts : List Flow.Term) : Bool := Nat.beq xs.length ts.length && (xs.zip ts).all fun (x, t) => match rd (bankAt p) x with | some u => sameT (strip u) t | none => false
def Tail.ok (g : Tail) : Bool :=
  ldIs g.ld0 g.K false && ldIs g.ld1 g.K true && rampOk g.ld0 (g.stm + 1) [] && rampOk g.sld (g.st + 1) [] &&
  ((List.range 4).all fun j => isAlu (g.stm + 1) (g.f + j) narrowO [varT (g.ld (j / 2)) (2 * (j % 2) + 1), varT (g.ld (j / 2)) (2 * (j % 2))]) &&
  useL.any (fun x => decide (x = (g.stm, 6, g.K % 5))) && useL.any (fun x => decide (x = (g.sld, 4, g.K % 5))) && (outG.any fun x => Nat.beq x.1 g.st && Nat.beq x.2.2.2.2 (8 * g.K)) &&
  (match line g.stm with | (none, .stmatrix 2 true _ xs) => regsOk g.stm xs [varT g.f 0, varT (g.f + 1) 0, varT (g.f + 2) 0, varT (g.f + 3) 0] | _ => false) &&
  (match line g.st with | (none, .st .weak (.sp .global) 4 _ xs) => regsOk g.st xs [varT g.sld 0, varT g.sld 1, varT g.sld 2, varT g.sld 3] | _ => false) &&
  (match tab segT g.stm, tab segT g.sld with | some a, some b => decide (a = b - 1) | _, _ => false) &&
  decide (g.ld0 < g.ld1 ∧ g.ld1 < g.f ∧ g.f + 3 < g.stm ∧ g.sld < g.st ∧ 4952 ≤ g.ld0 ∧ g.stm < 5391 ∧ 4952 ≤ g.sld ∧ g.st < 5391 ∧ g.K < 15) && (tab segT g.stm).isSome && !within tailL g.stm
theorem tails_ok : (tails.all Tail.ok) = true := by decide +kernel
/-- Each piece's store is one of the results'. -/
theorem tail_at : ∀ K < 15, ∃ g ∈ tails, g.K = K ∧ ∃ x ∈ outG, x.1 = g.st ∧ x.2.2.2.2 = 8 * K := by decide

structure TailOk (g : Tail) : Prop where
  lds : ldIs g.ld0 g.K false = true ∧ ldIs g.ld1 g.K true = true
  ramp : rampOk g.ld0 (g.stm + 1) [] = true ∧ rampOk g.sld (g.st + 1) [] = true
  cvt : ∀ j < 4, isAlu (g.stm + 1) (g.f + j) narrowO [varT (g.ld (j / 2)) (2 * (j % 2) + 1), varT (g.ld (j / 2)) (2 * (j % 2))] = true
  use : (g.stm, 6, g.K % 5) ∈ useL ∧ (g.sld, 4, g.K % 5) ∈ useL
  stm : ∃ a xs, line g.stm = (none, .stmatrix 2 true a xs) ∧ regsOk g.stm xs [varT g.f 0, varT (g.f + 1) 0, varT (g.f + 2) 0, varT (g.f + 3) 0] = true
  st : ∃ a xs, line g.st = (none, .st .weak (.sp .global) 4 a xs) ∧ regsOk g.st xs [varT g.sld 0, varT g.sld 1, varT g.sld 2, varT g.sld 3] = true
  seg : ∃ a b, tab segT g.stm = some a ∧ tab segT g.sld = some b ∧ a = b - 1
  ord : g.ld0 < g.ld1 ∧ g.ld1 < g.f ∧ g.f + 3 < g.stm ∧ g.sld < g.st ∧ 4952 ≤ g.ld0 ∧ g.stm < 5391 ∧ 4952 ≤ g.sld ∧ g.st < 5391 ∧ g.K < 15
  tail : within tailL g.stm = false
theorem Tail.all {g : Tail} (hg : g ∈ tails) : TailOk g := by
  have h := List.all_eq_true.1 tails_ok g hg
  unfold Tail.ok at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, ⟨_, a6, rfl⟩⟩, ⟨_, a7, rfl⟩⟩, -⟩, a8⟩, a9⟩, b1⟩, b2⟩, -⟩, b4⟩ := h
  refine ⟨⟨a1, a2⟩, ⟨a3, a4⟩, fun j hj => List.all_eq_true.1 a5 j (List.mem_range.2 hj), ⟨a6, a7⟩, ?_, ?_, ?_, b2, b4⟩
  · split at a8
    · rename_i hl; exact ⟨_, _, hl, a8⟩
    · cases a8
  · split at a9
    · rename_i hl; exact ⟨_, _, hl, a9⟩
    · cases a9
  · split at b1
    · rename_i h1 h2; exact ⟨_, _, h1, h2, of_decide_eq_true b1⟩
    · cases b1

/-- **The byte of shared memory that a lane reads of a row** is where the lane that has the row's number puts it. -/
theorem who_result : ((List.range 5).all fun r => (List.range 2).all fun h => (List.range 4).all fun v => (List.range 32).all fun l => (List.range 4).all fun n => (List.range 4).all fun β =>
    let R := 8 * (l % 16) + (2 * n + β / 2); let y := 2 * v + l / 16
    decide (who true (plc 4 r (8 + 4 * h + v) l 0 n + β) = (6, r, 8 + 4 * h + R / 32, 4 * (R % 8) + y / 2, 2 * (R / 8 % 4) + y % 2)) && Nat.beq (plc 6 r (8 + 4 * h + R / 32) (4 * (R % 8) + y / 2) 0 (2 * (R / 8 % 4) + y % 2) + β % 2) (plc 4 r (8 + 4 * h + v) l 0 n + β)) = true := by decide +kernel
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.who_result
#print axioms Lachesis.MegaMoe.Num.Tail.all
