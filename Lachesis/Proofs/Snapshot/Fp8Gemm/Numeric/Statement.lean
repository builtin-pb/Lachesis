import Proofs.Snapshot.Fp8Gemm.Numeric.Sum
import Proofs.Snapshot.Fp8Gemm.Numeric.Carried

/-! # How far the output is from the exact scaled product

`out[i,j]` should be `aᵢ · (bⱼ · Σₖ A[i,k] · B[k,j])`. The kernel rounds three ways. The tensor cores sum 32 products at a
time: by the model's measured reading of them (D15; PTX does not say), each term is cut to 25 bits below the largest and
the sum rounded toward zero to single precision. Two single-precision products apply the scales. One conversion gives
`bf16`. `Within` bounds the whole at each element whose own row, column and scales are finite and whose scaled sum stays
clear of overflow (`Clear`).

The sum's part of the bound is relative to the size of the terms (`bulk`), not to the result, as for any sum computed in
floating point: where the terms cancel, it can exceed the result. It grows with `K`: `3·10⁻⁴` of that size at
`K = 8192`, and `bf16`'s own rounding, `2⁻⁸`, from about `K = 105000`. `Numeric/Sample.lean` shows inputs of every size at
which the premises hold and the whole bound is small. -/
namespace Lachesis.Gemm.Numeric
open Front Result
open Lachesis.Float (e4m3 f32 bf16)
open Finset (range)

variable (ℓ : KLaunch) (d : KDecoded)

/-- The byte the launch put at `g`; 0 where there is none, as a tile load pads. -/
def byte (g : Option Loc) : Nat := match g.map (ℓ.init d) with
  | some (.num v) => v
  | _ => 0

/-- Entry `k` of line `i` of the operand at `base`: row `i` of `A`, or column `i` of `B`. -/
def item (base lines i k : Nat) : Nat := byte ℓ d (entry ℓ base lines i k)

/-- The float that a scale array holds for line `i`. -/
def factor (base : Nat) (perLine : Bool) (i : Nat) : Nat :=
  byte ℓ d (scale ℓ base perLine i 0) + 2^8 * byte ℓ d (scale ℓ base perLine i 1) +
    2^16 * byte ℓ d (scale ℓ base perLine i 2) + 2^24 * byte ℓ d (scale ℓ base perLine i 3)

abbrev itemA (i k : Nat) : Nat := item ℓ d (tensor ℓ d 128) (M ℓ) i k
abbrev itemB (j k : Nat) : Nat := item ℓ d (tensor ℓ d 384) (N ℓ) j k
abbrev factorA (i : Nat) : Nat := factor ℓ d (word ℓ 1280 8) (word ℓ 1288 1 == 1) i
abbrev factorB (j : Nat) : Nat := factor ℓ d (word ℓ 1296 8) (word ℓ 1304 1 == 1) j

/-- **The exact product's element**, over the reals. -/
noncomputable def product (i j : Nat) : ℝ := ∑ k ∈ range (K ℓ), val e4m3 (itemA ℓ d i k) * val e4m3 (itemB ℓ d j k)

/-- **What `out[i,j]` should be.** -/
noncomputable def ideal (i j : Nat) : ℝ := val f32 (factorA ℓ d i) * (val f32 (factorB ℓ d j) * product ℓ d i j)

/-- The terms' total size: the sum of their magnitudes, with each subnormal factor counted as the smallest normal, `2⁻⁶`
(`size`), as the tensor cores align it. -/
noncomputable def bulk (i j : Nat) : ℝ := ∑ k ∈ range (K ℓ), size e4m3 (itemA ℓ d i k) * size e4m3 (itemB ℓ d j k)

/-- **What the bound asks at `(i, j)`**: no NaN in row `i` of `A` or column `j` of `B`, finite scales, and room: the
column's scale is applied first, then the row's, and neither product may come near single precision's limit (`2¹¹⁹` is
enough, not the limit itself). -/
structure Clear (i j : Nat) : Prop where
  A : ∀ k < K ℓ, (e4m3.ex false (itemA ℓ d i k)).fin = true
  B : ∀ k < K ℓ, (e4m3.ex false (itemB ℓ d j k)).fin = true
  a : (f32.ex false (factorA ℓ d i)).fin = true
  b : (f32.ex false (factorB ℓ d j)).fin = true
  room : max 1 |val f32 (factorA ℓ d i)| * (|val f32 (factorB ℓ d j)| * bulk ℓ d i j) ≤ 2^119

/-- **The error allowed at `out[i,j]`**: `2⁻⁸` of the ideal value for `bf16`'s rounding and `2⁻²²` for the two products';
`5·2⁻²²` of the scaled terms' size for each 32 of `K`; and underflow. -/
noncomputable def allowed (i j : Nat) : ℝ :=
  (1/2^8+1/2^22) * |ideal ℓ d i j| +
    5*((K ℓ+31)/32 : Nat)/2^22 * (|val f32 (factorA ℓ d i) * val f32 (factorB ℓ d j)| * bulk ℓ d i j) +
    |val f32 (factorA ℓ d i)|/2^149 + 1/2^133

/-- **Every clear element is finite and within the allowed error of the ideal**: its two bytes end holding one word, a
finite `bf16` that close. -/
def Within {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ i < M ℓ, ∀ j < N ℓ, Clear ℓ d i j → ∃ ls w, bytesAt ℓ (tensor ℓ d 1664 + 2 * (N ℓ * i + j)) 2 = some ls ∧
    (∀ v, Ends X ls v ↔ v = w) ∧ (bf16.ex false w).fin = true ∧ |val bf16 w - ideal ℓ d i j| ≤ allowed ℓ d i j

end Lachesis.Gemm.Numeric
