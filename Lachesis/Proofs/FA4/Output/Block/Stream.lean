import Proofs.FA4.Output.Conversion
import Proofs.FA4.Output.Block.Exponent
import Proofs.FA4.Output.Block.Product

/-!
# One output column on a stream of key blocks

The physical tile, CTA, instruction addresses and correction path are
private to each kernel. A frame retains the actual words and the writer
of the last PV result. A stream joins them at the saved maximum, sum
and incoming accumulator of each successive visit. B is local to this
tile. Only n of the 128 B columns have positive exact weight.
-/

namespace Lachesis.FA4.Out

structure Row where
  old : Nat
  prev : Nat
  S : Nat → Nat
  m : Nat
  factor : Nat
  offset : Nat
  P32 : Nat → Nat
  sum : Nat
  O : Nat → Nat

namespace Online

open Lachesis.Float (Fmt f16 bf16 f32)
open Softmax (Mask Center Pair RowSum single)

/-- The exact scaled logits, V words and error premises for one column. -/
structure Column where
  fmt : Fmt
  precision : Precision
  scale : Nat
  n : Nat
  B : Nat
  e : Nat
  score : Nat → ℝ
  V : Nat → Nat
  κ : ℝ
  M : ℝ
  width : scale < 2^32
  positive : (f32.ex false scale).pos = true
  count : B ≤ 8192
  cover : n ≤ 128*B
  budget : 0 ≤ κ ∧ κ ≤ 2^10
  magnitude : (M = 0 ∨ precision.absolute ≤ M ∧ 1/2^104 ≤ M) ∧ M ≤ 2^15
  operand : ∀ j, Numerics.Operand fmt (V j)
  bound : ∀ j < n, |val fmt (V j)| ≤ M
  format : fmt = f16 ∧ precision.absolute = 1/2^25 ∨ fmt = bf16 ∧ 1/2^104 ≤ M
  rounding : Converted fmt precision

def Column.start (a : Column) (z : Nat) := 128*(a.B-1-z)

theorem Column.nonneg (a : Column) : 0 ≤ a.M := by
  rcases a.magnitude.1 with h|⟨_,h⟩ <;> linarith

noncomputable def Column.scaled (a : Column) (m : Nat) := val f32 a.scale * val f32 m

/-- The unscaled word is safe for the maximum and the subtraction.
After scaling it approximates an actual retained score. -/
structure Reference (a : Column) (m : Nat) : Prop where
  width : m < 2^32
  finite : (f32.ex false m).fin = true
  raw : |val f32 m| ≤ 8*2^36
  bound : |a.scaled m| ≤ a.κ
  approx : ∃ j < a.n, |a.scaled m - a.score j| ≤ 80/2^24*a.κ

/-- Score, mask, probability, denominator and PV data for one visit.
W relates the computed PV word to its actual tensor-memory write. -/
structure Frame (a : Column) (z : Nat) (s : Row) (W : Nat → Prop) : Prop where
  index : z < a.B
  words : ∀ k < 128, s.S k < 2^32 ∧ (f32.ex false (s.S k)).fin = true ∧
    |val f32 (s.S k)| ≤ 8*2^36
  scores : ∀ k < 128, a.start z+k < a.n →
    |a.scaled (s.S k)| ≤ a.κ ∧ |a.scaled (s.S k)-a.score (a.start z+k)| ≤ 80/2^24*a.κ
  soft : ∃ X, Mask a.n (a.start z) s.S X ∧
    Center (z == 0) a.scale X s.old s.m s.factor s.offset ∧
    ∀ k < 64, Softmax.Pair a.scale X s.offset k (s.P32 (2*k)) (s.P32 (2*k+1))
  sum : RowSum (z == 0) s.prev s.factor s.P32 s.sum
  product : ∃ p : Nat → Nat,
    (∀ k < 128, ∃ y, (AluOp.fcvt (.flt f32) a.fmt 2 1 .rn false false false).gives
      [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧ p k = bits y (16*(k%2)) 16) ∧
    ∀ w, Numerics.chain (Numerics.dot ⟨.tc,a.fmt,a.fmt,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      p (fun k => a.V (a.start z+k)) (s.O a.e) 8 = some w → W w

/-- Visits in program order. The ballot may bypass a multiplication only
when this row's own factor is exactly one. -/
inductive Stream (a : Column) : Nat → Row → (Nat → Prop) → Prop
  | first {s W} (body : Frame a 0 s W)
      (init : s.old = 0xff800000 ∧ s.prev = 0 ∧ s.factor = 0x3f800000 ∧ s.O a.e = 0) :
      Stream a 0 s W
  | next {z s t U W} (earlier : Stream a z t U) (body : Frame a (z+1) s W)
      (link : s.old = t.m ∧ s.prev = t.sum)
      (carry : ∀ u, U u → (f32.ex false s.factor).fin = true → val f32 s.factor ≤ 1 →
        (s.factor = 0x3f800000 ∧ s.O a.e = u) ∨ (single .mul).gives [u,s.factor] (s.O a.e)) :
      Stream a (z+1) s W

/-- At a visit boundary, either there is an actual retained reference or
no retained keys have yet been seen. In the latter case both accumulated
quantities are exactly zero. -/
structure Boundary (a : Column) (z b m l o : Nat) : Prop where
  denominator : (f32.ex false l).fin = true
  numerator : (f32.ex false o).fin = true
  active : b < a.n → Reference a m ∧
    Steps a.precision a.n a.score (fun j => val a.fmt (a.V j)) a.κ a.M z b
      (a.scaled m) (val f32 l) (val f32 o)
  empty : a.n ≤ b → m = 0xff800000 ∧ val f32 l = 0 ∧ val f32 o = 0

end Online
end Lachesis.FA4.Out
