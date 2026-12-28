import Kernels.MoeGemmSecond.Results
import Mathlib.Algebra.BigOperators.Intervals

/-!
# How far the output is from the exact product

`exact` is what an element should be: over the real numbers, the sum of all 2,048 products of a token's number times its scale by the row of weight's number times its scale. The kernel's element is not that sum. Three things are lost, each a term of `allowed`:

* **`|exact| / 2⁸`: the last rounding**, to bf16, whose numbers have 8 significant bits.
* **`73 / 2²⁰` of `bulk`: the running sum.** It is added up in 64 steps of 32 products. In each step the tensor cores cut the 32 products and the sum so far at 25 bits below the largest of them, and cut the result to the 24 bits of single precision: at most `36 / 2²⁵` of the products' whole size in a step (`32 / 2²⁵` and `1 / 2²³`), `64 · 36 / 2²⁵`, about `7 · 10⁻⁵`, in all.
* **`1 / 2¹³³`: underflow**, where the numbers of bf16 and of single precision end.

**The sum's term is relative to `bulk`, the products' sizes added up, not to the result.** So the bound says little of an element whose products nearly cancel: where `|exact|` is below about `7 · 10⁻⁵` of `bulk`, it does not even give the element's sign. It takes every cut to be as large as it can be and all of them to add up, which real cuts, toward zero from both sides, do not.

`size` counts a number below `2⁻⁶`, the least normal FP8 number, as `2⁻⁶`, since the tensor cores align it so; a zero counts nothing.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Lachesis.Float (e4m3 f32 bf16)
open Finset (range)

/-- The real number that bits `w` of a format stand for (0 for a NaN or an infinity), and that a scale's byte stands for. -/
noncomputable def val (f : Float.Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)
noncomputable def factor (x : Nat) : ℝ := 2 ^ ((x : ℤ) - 127)

/-- An FP8 number's size. -/
noncomputable def size (w : Nat) : ℝ := if val e4m3 w = 0 then 0 else max |val e4m3 w| (1 / 2 ^ 6)

section
variable (k : KLaunch) (g m n : Nat)

/-- **The exact element** for expert `g`'s token `m` and row of weight `n`. -/
noncomputable def exact : ℝ := ∑ i ∈ range 2048, (val e4m3 (weightAt k g n i) * factor (weightScale k g n (i / 128))) * (val e4m3 (tokenAt k g m i) * factor (tokenScale k g m (i / 128)))

/-- The size of its products together. -/
noncomputable def bulk : ℝ := ∑ i ∈ range 2048, (size (weightAt k g n i) * factor (weightScale k g n (i / 128))) * (size (tokenAt k g m i) * factor (tokenScale k g m (i / 128)))

/-- **What the bound asks of the token and the row**: no NaN among their numbers and scales, and room in single precision. FP8 has no infinity, and a scale is a power of two from `2⁻¹²⁷` on. -/
structure Clear : Prop where
  weight : ∀ i < 2048, (e4m3.ex false (weightAt k g n i)).fin = true
  token : ∀ i < 2048, (e4m3.ex false (tokenAt k g m i)).fin = true
  weightScale : ∀ j < 16, weightScale k g n j ≠ 255
  tokenScale : ∀ j < 16, tokenScale k g m j ≠ 255
  room : bulk k g m n ≤ 2 ^ 126

/-- **The error allowed.** -/
noncomputable def allowed : ℝ := |exact k g m n| / 2 ^ 8 + 73 / 2 ^ 20 * bulk k g m n + 1 / 2 ^ 133
end

/-- **Every clear element ends finite and within the allowed error of the exact one**: of each expert's tiles, so of all its tokens. -/
def Accurate (k : KLaunch) {E : Type} (G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ g < 32, ∀ m < count k g, ∀ n < 7168, Clear k g m n → ∃ ls w, bytesAt k (Mat.out.addr k (g * M k + m) n 0) 2 = some ls ∧ (∀ v, Ends G ls v ↔ v = w) ∧
    (bf16.ex false w).fin = true ∧ |val bf16 w - exact k g m n| ≤ allowed k g m n

end Lachesis.MoeGemmSecond
