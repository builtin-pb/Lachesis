import Kernels.GemmFp4.Unit
import Kernels.GemmFp4.Places

/-! # Unit footprints and copies into Tensor Memory -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxHeartbeats 650000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-! ## The stages' bytes -/

/-- `n` bytes from `o` in one of a stage's buffers. -/
def Spans (s o n : Nat) : Prop := bufA s ≤ o ∧ o + n ≤ bufA s + 16384 ∨ bufB s ≤ o ∧ o + n ≤ bufB s + 16384 ∨
  bufSA s ≤ o ∧ o + n ≤ bufSA s + 2048 ∨ bufSB s ≤ o ∧ o + n ≤ bufSB s + 4096

instance {s o n : Nat} : Decidable (Spans s o n) := by unfold Spans; infer_instance

theorem Spans.sub {s o n o' n' : Nat} (a : Spans s o n) (lo : o ≤ o') (hi : o' + n' ≤ o + n) : Spans s o' n' := by unfold Spans at *; omega

/-- A byte lies in one stage. -/
theorem Spans.one {s s' o : Nat} (hs : s < 5) (hs' : s' < 5) (a : Spans s o 1) (b : Spans s' o 1) : s = s' := by
  unfold Spans bufA bufB bufSA bufSB at *; omega

theorem Spans.inside {s o : Nat} (hs : s < 5) (a : Spans s o 1) : 33792 ≤ o ∧ o < 228352 := by unfold Spans bufA bufB bufSA bufSB at *; omega

/-! ## The units, access by access -/

theorem side_at {q : Nat} {c : Side Loc} (hc : [side t 0,side t 1][q]? = some c) : q < 2 ∧ c = side t q := by
  rcases q with _ | _ | q <;> simp at hc <;> exact ⟨by omega,hc.symm⟩

/-- A read that feeds an operand. -/
abbrev feed (fp : List Loc) (o : AsyncOperand) (x : Val) : Access Loc Nat .unit := ⟨fp,.read .weak (.feed o) x⟩

def fillFrom (s q : Nat) : Nat := if q < 4 then 77952 + 128 * s + 32 * q else 78592 + 256 * s + 32 * (if q % 2 = 0 then (q-4) / 2 else (q-5) / 2 + 4)

/-- Where the `q`-th copy's chunk lies at stage `s`: `A`'s four chunks, then `B`'s eight, the first and the second half of a tile's rows in turn. -/
def chunkOf (s q : Nat) : Nat := if q < 4 then bufSA s + 512 * q else bufSB s + 512 * (if q % 2 = 0 then (q-4) / 2 else (q-5) / 2 + 4)

/-- Where a plain descriptor's rows begin. -/
def lies (a o : Nat) : Bool := (Desc.of a).any fun d => d.swizzle == 0 && d.stride == 128 && d.start == 1024 + o

theorem chunks_lie : ∀ s < 5, ∀ q < 12, lies (descOf 16392 (fillFrom s q)) (chunkOf s q) := by decide +kernel

/-! ## The bytes and cells they reach -/

/-- The footprint is the cells of CTA `u`, of its 128 rows, that `P` names by row and column. -/
def Covers (fp : List Loc) (u : Nat) (P : Nat → Nat → Prop) : Prop := ∀ l, l ∈ fp ↔ ∃ a b, l = .cell u a b ∧ a < 128 ∧ P a b

theorem covers_chunk {w col : Nat} (hw : w < 4) : Covers (chunkCells u w col) u fun a b => a / 32 = w ∧ col ≤ b ∧ b < col + 4 := by
  intro l
  simp only [chunkCells,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩; exact ⟨_,_,rfl,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,e,lo,hi⟩; exact ⟨a % 32,by omega,b - col,by omega,by congr 1 <;> omega⟩

theorem covers_sum {d : Nat} : Covers (sumCells u d) u fun _ b => d ≤ b ∧ b < d + 256 := by
  intro l
  simp only [sumCells,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩; exact ⟨_,_,rfl,hr,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,lo,hi⟩; exact ⟨a,ha,b - d,by omega,by congr 1; omega⟩

theorem covers_a {c : Nat} : Covers (factorCellsA u c) u fun a b => b = c + a / 32 := by
  intro l
  simp only [factorCellsA,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,rfl⟩; exact ⟨_,_,rfl,hr,rfl⟩
  · rintro ⟨a,_,rfl,ha,rfl⟩; exact ⟨a,ha,rfl⟩

theorem covers_b {c : Nat} : Covers (factorCellsB u c) u fun _ b => c ≤ b ∧ b < c + 8 := by
  intro l
  simp only [factorCellsB,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨p,hp,j,hj,rfl⟩; exact ⟨_,_,rfl,by omega,by omega,by omega⟩
  · rintro ⟨a,b,rfl,ha,lo,hi⟩; exact ⟨a / 32,by omega,32 * (b - c) + a % 32,by omega,by congr 1 <;> omega⟩

end Lachesis.GemmFp4
