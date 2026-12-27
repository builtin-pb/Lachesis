import Kernels.SparseAttention.Spec

/-! # From scores to sums

Use a single exact weight for each position throughout a row. It need
not fit in a float. The shift, common to both warps, is taken at the
end of each tile. The two approximations to a change of shift can
differ. Before any position is selected there is no mass to rescale. -/

namespace Lachesis.SparseAttention
open Lachesis.Float (f32)
open Finset (range)
noncomputable section

/-- An exact quantity in the denominator or numerator of the shifted mean.
The outer range counts *finished* tiles. -/
def running (z : Nat → Nat → ℝ) (n : Nat) : ℝ :=
  ∑ t ∈ range n, ∑ j ∈ range 64, z t j

local notation "v[" x "]" => value f32 x

structure Online (w : Row) (n h : Nat) (T : ℝ) (z : Nat → Nat → ℝ) (shift : Nat → ℝ) : Prop where
  tiles : 2 ≤ n ∧ n ≤ 32
  size : 0 ≤ T ∧ T ≤ 1024
  positive : ∀ t < n, 0 < shift t
  weight : ∀ t < n, ∀ j < 64, 0 ≤ z t j ∧ z t j * shift t ≤ 100
  power : ∀ t < n, ∀ j < 64, let p := (w.lane t (j/32) h).power (j%32)
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 100 ∧
    |v[p] - z t j * shift t| ≤ (0.000010*T + 0.0000015)*(z t j * shift t) + 1/2^145
  factor : ∀ t < n, ∀ b < 2, let p := (w.lane t b h).factor
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 1.001 ∧
    (¬ w.moves t b → p = one) ∧
    (0 < t → shift t ≤ shift (t-1) ∧
      (running z t ≠ 0 →
        |v[p] - shift t / shift (t-1)| ≤
          (0.0000001*T + 0.000001) * (shift t / shift (t-1)) + 1/2^145))
  base : 0.95 ≤ running z n * shift (n-1)

end
end Lachesis.SparseAttention
