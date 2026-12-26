import Kernels.GemmListener.Contract
import Proofs.Kit.Value.Final
import Mathlib.Basic.Real.Basic

/-!
# What the product computes, and how far it is from the exact one

Every complete execution of every launch that `Contract` admits leaves in `out` at row `i` and column `j`

    a · (b · Σ tokens[i, q] · weight[j, q]),    a the scale of row `i`, b that of column `j`,

rounded on the way: the sum by the tensor cores, 32 terms at a time (`sum`), the two products to f32 and the last number to bf16 (`Scaled`). **`Element`** says it number by number, bit for bit where every number that enters is finite and neither product with a scale is a NaN: there the result is the same in every run, whatever block took the square, and does not depend on the other rows and columns. **`Close`** bounds the distance from the exact result over the reals. `Confined` says that nothing in global memory is written but the result.

At the edges of the result, and where 128 does not divide `K`, a tile reaches past its array: the copies fill zeros there, and what comes out past the result is not stored.
-/

namespace Lachesis.GemmListener
open Front Numerics
open Lachesis.Float (e4m3 f32 bf16)

/-! ## The numbers that the launch starts from -/

section
variable (k : KLaunch) (d : KDecoded)

/-- The byte at address `a` when the kernel starts. -/
def byte (a : Nat) : Nat := match (k.allocLoc 1 a).map (k.init d) with | some (.num v) => v | _ => 0

/-- Number `q` of a line of an FP8 array, zero past the line's end; and the f32 at address `a`. -/
def token (i q : Nat) : Nat := if q < K k then byte k d (Arr.tokens.addr k + K k * i + q) else 0
def weight (j q : Nat) : Nat := if q < K k then byte k d (Arr.weight.addr k + K k * j + q) else 0
def single (a : Nat) : Nat := ((List.range 4).map fun b => 256 ^ b * byte k d (a + b)).sum

/-- The scale of row `i`, and that of column `j`: its own, or the only one. -/
def rowScale (i : Nat) : Nat := single k d (Arr.tokenScale.addr k + 4 * if field k 1288 1 = 1 then i else 0)
def columnScale (j : Nat) : Nat := single k d (Arr.weightScale.addr k + 4 * if field k 1304 1 = 1 then j else 0)

/-! ## The arithmetic, instruction by instruction -/

/-- The tensor cores' path: FP8 by FP8, 32 terms at a time, summed in f32. -/
def core : Key := { instr := .tc, a := e4m3, b := e4m3, d := f32, k := 32, arch := Env.b300 }

/-- **The sum for row `i` and column `j`**: from zero, 32 terms at a step, four steps for each 128 numbers that a stage holds. None where a number that is not finite enters. -/
def sum (i j : Nat) : Option Nat :=
  (List.range (4 * ((K k + 127) / 128))).foldlM (fun c s =>
    dot core blackwell [] [] ⟨(List.range 32).map fun q => token k d i (32 * s + q), operand_length⟩ ⟨(List.range 32).map fun q => weight k d j (32 * s + q), operand_length⟩ c) 0

/-- **`v` is `bf16(a · (b · x))`** as the kernel reckons it. A relation, since PTX leaves a NaN's bits open. -/
def Scaled (x a b v : Nat) : Prop :=
  let times := AluOp.flt .mul f32 1 .rn false false
  ∃ p q, times.gives [b, x] p ∧ times.gives [a, p] q ∧ (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [q] v

/-! ## Over the reals -/

/-- The real number that `w` stands for in format `f`, where it is finite. -/
noncomputable def val (f : Float.Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- **What `out[i, j]` should be.** -/
noncomputable def ideal (i j : Nat) : ℝ :=
  val f32 (rowScale k d i) * (val f32 (columnScale k d j) * ((List.range (K k)).map fun q => val e4m3 (token k d i q) * val e4m3 (weight k d j q)).sum)

/-- A factor's size, by which the tensor cores line up their terms: its magnitude, but at least `2 ^ -6`, the smallest normal number of the format; nothing for a zero. -/
noncomputable def size (w : Nat) : ℝ := if val e4m3 w = 0 then 0 else max |val e4m3 w| (2 ^ (-6 : ℤ))

/-- The terms' total size. -/
noncomputable def bulk (i j : Nat) : ℝ := ((List.range (K k)).map fun q => size (token k d i q) * size (weight k d j q)).sum

/-- **What the bound asks at `(i, j)`**: no NaN in the row or the column (FP8 has no infinity), finite scales, and room: neither product comes near the largest f32 (`2 ^ 119` is enough, not the limit). -/
structure Clear (i j : Nat) : Prop where
  row : ∀ q < K k, (e4m3.ex false (token k d i q)).fin = true
  column : ∀ q < K k, (e4m3.ex false (weight k d j q)).fin = true
  scales : (f32.ex false (rowScale k d i)).fin = true ∧ (f32.ex false (columnScale k d j)).fin = true
  room : max 1 |val f32 (rowScale k d i)| * (|val f32 (columnScale k d j)| * bulk k d i j) ≤ 2 ^ 119

/-- **The error allowed**: `2 ^ -8` of the exact result, bf16's own rounding, and `2 ^ -22` for the two products; for the sum, `5 · 2 ^ -22` of its terms' size, scaled, for each 32 of them; and a little where numbers fall below the smallest normal ones. The sum's part is relative to the terms, not to the result, as for any sum of floats: at `K = 8192` it is `3 · 10 ^ -4` of their size, more than the result where they cancel. At `K = 8192`, tokens 448, weights 128 and scales 1/256 and 1/128, it is 60.4 on a result of 14336, 0.42 %. **Where the terms cancel, the bound can use up the whole result:** with 4,095 of those weights negated the exact result is 3.5 and the bound 4.39, so not even the sign is sure. -/
noncomputable def allowed (i j : Nat) : ℝ :=
  (1 / 2 ^ 8 + 1 / 2 ^ 22) * |ideal k d i j| + 5 * ((K k + 31) / 32 : Nat) / 2 ^ 22 * (|val f32 (rowScale k d i) * val f32 (columnScale k d j)| * bulk k d i j) +
    |val f32 (rowScale k d i)| / 2 ^ 149 + 1 / 2 ^ 133

/-! ## What a run leaves -/

variable {E : Type} (X : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- At the end `out[i, j]` holds `v`, and no other number. -/
def Holds (i j v : Nat) : Prop := ∃ ls, bytesAt k (Arr.out.addr k + 2 * (N k * i + j)) 2 = some ls ∧ ∀ w, Ends X ls w ↔ w = v

/-- **Each number of the result is its sum, scaled.** Where a number that is not finite enters the sum, only that the result holds some number. -/
def Element (i j : Nat) : Prop := ∃ v, Holds k X i j v ∧ ∀ x, sum k d i j = some x → Scaled x (rowScale k d i) (columnScale k d j) v

/-- **Each clear number of the result is finite, and within the allowed error of the exact one.** -/
def Close (i j : Nat) : Prop := Clear k d i j → ∃ v, Holds k X i j v ∧ (bf16.ex false v).fin = true ∧ |val bf16 v - ideal k d i j| ≤ allowed k d i j

/-- **Nothing else is written** in global memory. -/
def Confined : Prop := ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global → ∃ b < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + b) = some l

end

end Lachesis.GemmListener
