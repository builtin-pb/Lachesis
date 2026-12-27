import Mathlib.Probability.UniformOn
import Model.Approx
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Log

/-!
# Subtractive dither for a four-bit attention cache

The encoder sees finite BF16 coordinates in the chosen basis. The stored step is a BF16 value.
All subsequent arithmetic, including the softmax and its scale, is over the reals or integers.
The expectation is a finite average. No hypothesis on the data or on a random generator.

The four guarantees are in `Claim.lean`.
-/

open Lachesis.Float (bf16)
open Real
open scoped RealInnerProductSpace

namespace Dither
noncomputable section

abbrev Coord := Fin 128
abbrev Row := EuclideanSpace ℝ Coord
abbrev BF16 := {w : Fin 65536 // (bf16.ex false w.val).fin = true}
abbrev Input := Coord → BF16
abbrev Bytes := Coord → Fin 256

def number (b : BF16) : ℝ := ((bf16.ex false b.val.val).toRat : ℝ)

def original (x : Input) : Row := WithLp.toLp 2 fun j => number (x j)

/-- Round 2 peak / 15 upward in the finite BF16 set. The least positive step used
by this grid is 2^(-116). A zero row has step zero. -/
def possibleSteps (x : Input) : Set ℝ :=
  let peak := Finset.univ.sup' Finset.univ_nonempty fun j => |number (x j)|
  let target := if peak = 0 then 0 else max (1 / 2 ^ 116) (2 * peak / 15)
  {s | (∃ b : BF16, number b = s) ∧ target ≤ s}

def step (x : Input) : ℝ := sInf (possibleSteps x)

/-- Nearest integer, breaking exact half ties toward the even neighbor. -/
def nearestEven (z : ℝ) : ℤ :=
  let l := ⌊z⌋
  if z < l + (1/2 : ℝ) ∨ (z = l + (1/2 : ℝ) ∧ l % 2 = 0) then l else l + 1

def phase (x : Input) (j : Coord) : ℤ :=
  if step x = 0 then 0 else nearestEven (256 * number (x j) / step x)

def snap (x : Input) : Row :=
  WithLp.toLp 2 fun j => step x * (phase x j : ℝ) / 256

/-- The integer before storage, with bias 8. Integer division floors, even for
negative numerators. No clipping, conversion to Nat or reduction modulo 16. -/
def encode (x : Input) (d : Bytes) (j : Coord) : ℤ :=
  (phase x j + ((d j).val : ℤ) - 128) / 256 + 8

/-- The decoder sees just the stored scale, nibbles and the same bytes. -/
def decode (s : ℝ) (code : Coord → ℤ) (d : Bytes) : Row :=
  WithLp.toLp 2 fun j => s * ((code j : ℝ) - 7 - ((d j).val + (1/2 : ℝ)) / 256)

structure Cache (n : ℕ) where
  key : Fin n → Input
  value : Fin n → Input
  compress : Fin n → Bool

variable {n : ℕ}

/-- One byte per position, role (false for keys, true for values) and coordinate.
Bytes at dense positions are immaterial. -/
abbrev Offsets (n : ℕ) := Fin n → Bool → Bytes

/-- Apply a row transform only where compressed. -/
def read (c : Cache n) (x : Fin n → Input) (f : Fin n → Input → Row) (i : Fin n) : Row :=
  if c.compress i then f i (x i) else original (x i)

def weights (q : Row) (k : Fin n → Row) (i : Fin n) : ℝ :=
  let w := fun j => exp (⟪q, k j⟫ / √128)
  w i / ∑ j, w j

/-- Ordinary attention on visible tokens. For no tokens the output is the empty sum. -/
def attention (q : Row) (k v : Fin n → Row) : Row :=
  ∑ i, weights q k i • v i

def exactOutput (c : Cache n) (q : Row) : Row :=
  attention q (original ∘ c.key) (original ∘ c.value)

def output (c : Cache n) (q : Row) (d : Offsets n) : Row :=
  let restore := fun (r : Bool) (i : Fin n) (x : Input) =>
    decode (step x) (encode x (d i r)) (d i r)
  attention q (read c c.key (restore false)) (read c c.value (restore true))

/-- Uniform on all assignments of the bytes of the indicated source. -/
def meanError {Ω : Type} [Fintype Ω] (c : Cache n) (q : Row) (bytes : Ω → Offsets n) : ℝ :=
  (∑ ω : Ω, ‖output c q (bytes ω) - exactOutput c q‖) / (Fintype.card Ω : ℝ)

/-- One constant mask and one per position bit, separately for each role. -/
abbrev Masks (n : ℕ) := Fin (Nat.clog 2 n + 1) → Bool → Bytes

def expand (m : Masks n) : Offsets n := fun i r j =>
  (List.finRange (Nat.clog 2 n)).foldl
    (fun d b => if i.val.testBit b.val then d ^^^ m b.succ r j else d)
    (m 0 r j)

/-! Compute every quantity in the bounds before drawing any offsets. -/

/-- Variance of the centered 256 midpoints of a unit bin, also the MGF proxy. -/
def variance : ℝ := (1 - 1 / 256 ^ 2) / 12

/-- The probabilities use all tokens. The sums below use just their compressed
part, without renormalizing. The two variances include the row scales. -/
structure Terms (n : ℕ) where
  shift : ℝ
  weight : Fin n → ℝ
  logitVar : Fin n → ℝ
  valueEnergy : Fin n → ℝ
  distance : Fin n → ℝ

def terms (c : Cache n) (q : Row) : Terms n :=
  let k := read c c.key (fun _ => snap)
  let v := read c c.value (fun _ => snap)
  let y := attention q k v
  { shift := ‖y - exactOutput c q‖
    weight := fun i => if c.compress i then weights q k i else 0
    logitVar := fun i =>
      if c.compress i then variance * step (c.key i) ^ 2 * ‖q‖ ^ 2 / 128 else 0
    valueEnergy := fun i =>
      if c.compress i then 128 * variance * step (c.value i) ^ 2 else 0
    distance := fun i => ‖v i - y‖ }

/-- Bound on the second moment of the centered attention numerator, before division
by the random normalizer. Shared by the independent and pairwise constructions. -/
def Terms.numeratorSq (t : Terms n) : ℝ :=
  (∑ i, t.weight i * (exp (t.logitVar i / 2) - 1) * t.distance i) ^ 2 +
    ∑ i, t.weight i ^ 2 * ((exp (2 * t.logitVar i) - 1) * t.distance i ^ 2 +
      exp (2 * t.logitVar i) * t.valueEnergy i)

/-- Row-specific bound with independent bytes. -/
def Terms.bound (t : Terms n) : ℝ :=
  t.shift + exp (∑ i, t.weight i ^ 2 * t.logitVar i) * √t.numeratorSq

/-- Same numerator with a second-moment estimate of the inverse normalizer
using only pairs of rows. The leading 1 includes the dense probability mass. -/
def Terms.maskBound (t : Terms n) : ℝ :=
  let factorSq := (1 + ∑ i, t.weight i * (exp (t.logitVar i / 2) - 1)) ^ 2 +
    ∑ i, t.weight i ^ 2 * (exp (2 * t.logitVar i) - exp (t.logitVar i))
  t.shift + √factorSq * √t.numeratorSq

/-- Use the largest compressed logit variance, the concentration of the weights,
the sum and sum of squares of weighted value distances, and weighted value noise. -/
def Terms.simple (t : Terms n) : ℝ :=
  let a := sSup (insert 0 (Set.range t.logitVar))
  let P := ∑ i, t.weight i ^ 2
  let A := ∑ i, t.weight i * t.distance i
  let B := ∑ i, (t.weight i * t.distance i) ^ 2
  let T := ∑ i, t.weight i ^ 2 * t.valueEnergy i
  t.shift + exp (P * a) *
    √(((exp (a / 2) - 1) * A) ^ 2 + (exp (2 * a) - 1) * B + exp (2 * a) * T)

end
end Dither
