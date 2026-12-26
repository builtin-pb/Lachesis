import Kernels.GemmFp4.Target
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Proofs.Kit.Value.Final

/-! # How far the output is from the exact scaled product

`out[i,j]` should be `alpha · Σₖ (A[i,k] · a[i,k/16]) · (B[j,k] · b[j,k/16])`, where `a` and `b` are the scale factors, one for
every 16 numbers of a row. The kernel rounds: the tensor cores add 64 terms at a time to a running sum in single precision;
one single-precision product applies `alpha`; and one conversion gives `bf16`. The statement below bounds the whole for each
element, where no scale factor is the NaN, `alpha` is finite and nothing overflows. -/
namespace Lachesis.GemmFp4.Numeric
open Front
open Lachesis.Float (e2m1 e4m3 f32 bf16)
open Finset (range)

variable (ℓ : KLaunch) (d : KDecoded)

/-- The byte the launch put at `g`; 0 where there is none, as a tile load pads. -/
def byte (g : Option Loc) : Nat := match g.map (ℓ.init d) with
  | some (.num v) => v
  | _ => 0

/-- Number `k` of line `i` of the operand at `base`: row `i` of `A` or of `B`, two numbers to a byte, the first in its low half. -/
def digit (base lines i k : Nat) : Nat := bits (byte ℓ d (two ℓ base lines i (k/2))) (4*(k%2)) 4

/-- The scale factor of line `i`'s `b`-th 16 numbers, 7 bits (`.ue4m3`). -/
def factor (base lines i b : Nat) : Nat := byte ℓ d (scale ℓ base lines i b) % 128

/-- The float at `alpha`'s address. -/
def alphaWord : Nat := ∑ t ∈ range 4, 2^(8*t) * byte ℓ d (ℓ.allocLoc 1 (alpha ℓ + t))

/-- The real number that bits `w` of format `f` stand for. -/
noncomputable def val (f : Float.Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- `A`'s and `B`'s numbers and factors, over the reals. -/
noncomputable abbrev a (i k : Nat) : ℝ := val e2m1 (digit ℓ d (tensor ℓ d 2) (M ℓ) i k)
noncomputable abbrev b (j k : Nat) : ℝ := val e2m1 (digit ℓ d (tensor ℓ d 4) (N ℓ) j k)
noncomputable abbrev sa (i k : Nat) : ℝ := val e4m3 (factor ℓ d (tensor ℓ d 6) (M ℓ) i (k/16))
noncomputable abbrev sb (j k : Nat) : ℝ := val e4m3 (factor ℓ d (tensor ℓ d 8) (N ℓ) j (k/16))
noncomputable abbrev α : ℝ := val f32 (alphaWord ℓ d)

/-- **The exact product's element.** -/
noncomputable def product (i j : Nat) : ℝ := ∑ k ∈ range (K ℓ), (a ℓ d i k * sa ℓ d i k) * (b ℓ d j k * sb ℓ d j k)

/-- A factor's size: a positive one below `2⁻⁶`, the smallest normal `.ue4m3`, counts as `2⁻⁶`. -/
noncomputable def size (s : ℝ) : ℝ := if s = 0 then 0 else max s (1/2^6)

/-- The terms' total size: the sum of their magnitudes, where no factor is subnormal. -/
noncomputable def bulk (i j : Nat) : ℝ := ∑ k ∈ range (K ℓ), |a ℓ d i k * b ℓ d j k| * (size (sa ℓ d i k) * size (sb ℓ d j k))

/-- **What the bound asks of the inputs**: no scale factor is the NaN, in the whole chunks that vLLM's quantizer writes, and
`alpha` is finite. Every 4-bit number is finite. -/
structure Values : Prop where
  A : ∀ i < M ℓ, ∀ b < 4 * tiles (K ℓ) 64, factor ℓ d (tensor ℓ d 6) (M ℓ) i b ≠ 127
  B : ∀ j < N ℓ, ∀ b < 4 * tiles (K ℓ) 64, factor ℓ d (tensor ℓ d 8) (N ℓ) j b ≠ 127
  alpha : (f32.ex false (alphaWord ℓ d)).fin = true

/-- An element whose scaled sum stays clear of overflow. -/
def Fits (i j : Nat) : Prop := |α ℓ d| * bulk ℓ d i j ≤ 2^120

/-- **The error allowed at `out[i,j]`**: `bf16`'s rounding of the exact scaled product and the single-precision product's, the
running sum's share of the scaled size for each 256 of `K`, and underflow. -/
noncomputable def allowed (i j : Nat) : ℝ :=
  (1/2^8 + 1/2^23) * |α ℓ d * product ℓ d i j| + 5 * tiles (K ℓ) 256 / 2^23 * (|α ℓ d| * bulk ℓ d i j) + 1/2^133

/-- **Every element that fits is finite and within the allowed error of the exact scaled product**: its two bytes end holding
one word, a finite `bf16` that close. -/
def Within {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ i < M ℓ, ∀ j < N ℓ, Fits ℓ d i j → ∃ ls w, bytesAt ℓ (tensor ℓ d 10 + 2 * (N ℓ * i + j)) 2 = some ls ∧
    (∀ v, Ends X ls v ↔ v = w) ∧ (bf16.ex false w).fin = true ∧ |val bf16 w - α ℓ d * product ℓ d i j| ≤ allowed ℓ d i j

end Lachesis.GemmFp4.Numeric
