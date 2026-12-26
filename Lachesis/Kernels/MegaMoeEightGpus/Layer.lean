import Kernels.MegaMoeEightGpus.Contract
import Mathlib

/-!
# What the eight ranks compute, and how far it is from the exact layer: a second claim

A row `x` with the experts `e₁ ... e₆` and the weights `w₁ ... w₆` gets

    y = shared(x) + Σₚ W₂[eₚ] · a(W₁[eₚ] · x, wₚ),    a(G, U, w) = w · g σ(g) · u,   g = min(G, 10), u = U held within ± 10, σ(g) = 1 / (1 + e⁻ᵍ),

where G and U are the first product's two halves, and `shared` is the same with the rank's own FP8 matrices and weight 1. The experts' matrices lie on their ranks, eight different GPUs; the result is on the row's own.

* **`Row`** says how a row of the output is made, instruction by instruction, from the numbers that the launches before gave. A row's output depends on its own numbers, weights and experts alone: not on the other rows, nor on the place that the rank gave it, nor on which block took it. It is a relation, not a function, since the kernel's `ex2.approx` and `rcp.approx` may give any of a few neighbouring numbers: a run settles the numbers between the products, each allowed by `Inner`, and the output follows from those.
* **`Close`** bounds the distance from `y`, reckoned over the reals from the numbers in the tokens, matrices and scales. Two errors make up nearly all of it, about half each where the terms of the sums cancel. The kernel rounds the numbers between the products to FP8, with three bits after the leading one, so each may be off by a sixteenth of itself. And the first product's sums may be off by `2 ^ -11` of their terms' total size, which moves the numbers between before they are rounded. The bound is for the worst case, in which every error goes the same way, and it is wide: with numbers drawn at random it was about five times the output itself, while the output was off by about 3 % (reckoned on the CPU with the model's arithmetic; the error was never more than 0.06 of the bound).
* **`Output`** adds that every byte of the outputs is written by its own call, that the ranks' words are left as the next call needs them, and that in global memory nothing else is written but the buffers.
-/

namespace Lachesis.MegaMoeEightGpus
open Front Numerics
open Lachesis.Float (e4m3 e2m1 f32 bf16)

/-! ## The matrix products -/

/-- The tensor cores' path: weights of type `a` by FP8 rows, a scale to each 32 terms, summed in f32. -/
def core (a : Elt) : Key := { instr := .tc, a, b := e4m3, d := f32, k := 32, arch := Env.b300, scale := some (.ue8m0, 32) }

/-- **One number of a product**: a row `w` of a matrix by a row `x`, `n` terms, 32 at a step from zero, each step with its two scales. None where a number that is not finite enters. -/
def product (a : Elt) (n : Nat) (w wScale x xScale : Nat → Nat) : Option Nat :=
  (List.range (n / 32)).foldlM (fun c q =>
    dot (core a) blackwell [wScale q] [xScale q] ⟨(List.range 32).map fun j => w (32 * q + j), operand_length⟩ ⟨(List.range 32).map fun j => x (32 * q + j), operand_length⟩ c) 0

/-! ## The arithmetic between them, instruction by instruction

Each is a relation on bits, since PTX leaves a NaN's bits open. A bf16 number is an f32's high half. -/

def Narrow (x y : Nat) : Prop := (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [x] y
def Times (x y z : Nat) : Prop := (AluOp.flt .mul f32 1 .rn false false).gives [x, y] z
def Plus (x y z : Nat) : Prop := (AluOp.flt .add f32 1 .rn false false).gives [x, y] z
def Magnitude (f : Float.Fmt) (x y : Nat) : Prop := (AluOp.flt .abs f 1 .rn false false).gives [x] y
/-- The larger, or the smaller, of two floats: where one is a NaN, the other. -/
def Larger (x y z : Nat) : Prop := (AluOp.flt (.pick true false 2) f32 1 .rn false false).gives [x, y] z
def Smaller (x y z : Nat) : Prop := (AluOp.flt (.pick false false 2) bf16 1 .rn false false).gives [x, y] z
/-- To FP8 e4m3, a number too large giving the largest. -/
def ToFp8 (x y : Nat) : Prop := (AluOp.fcvt (.flt f32) e4m3 1 1 .rn false false true).gives [x] y

/-- `1.0`, and `log₂ e` rounded, as f32; and 10 as bf16. -/
def one : Nat := 0x3F800000
def log2e : Nat := 0x3FB8AA3B
def ten : Nat := 0x4120

/-- **`a` is `w · g σ(g) · u`** as the kernel reckons it: gate and value rounded to bf16 and held at 10, and the sigmoid `1 / (1 + 2 ^ (-g · log₂ e))` by the approximate power and reciprocal. -/
def Activated (gate value w a : Nat) : Prop :=
  ∃ g₁ g u₁ u₂ u₃ s p q r b c, Narrow gate g₁ ∧ Smaller g₁ ten g ∧ Narrow value u₁ ∧ Magnitude bf16 u₁ u₂ ∧ Smaller u₂ ten u₃ ∧
    Times ((2 ^ 16 * g) ^^^ 2 ^ 31) log2e s ∧ Float.Holds .ex2 true [s] p ∧ Plus one p q ∧ Float.Holds .rcp true [q] r ∧
    Times (2 ^ 16 * g) r b ∧ Times b (2 ^ 16 * (u₃ ^^^ (u₁ &&& 2 ^ 15))) c ∧ Times c w a

/-- The largest magnitude among floats, NaNs passed over: found from 0, one at a time. -/
inductive Largest : List Nat → Nat → Prop
  | nil : Largest [] 0
  | cons {a as m b v} : Largest as m → Magnitude f32 a b → Larger m b v → Largest (a :: as) v

/-- The scale for 32 numbers whose largest magnitude is `m`, a power of two by its biased exponent: the least that brings `m` to 448 or below, and at least `2 ^ -22`. -/
def scaleOf (m : Nat) : Nat := max ((m + (2 ^ 23 - 1) - 0x600000) % 2 ^ 32 / 2 ^ 23) 113 - 8

/-- **32 numbers between the products**: the bytes `z` and their scale `s`, from 32 gates and values and the row's weight. -/
def Inner (gate value : List Nat) (w : Nat) (z : List Nat) (s : Nat) : Prop :=
  ∃ a m, a.length = 32 ∧ (∀ i < 32, Activated (gate.getD i 0) (value.getD i 0) w (a.getD i 0)) ∧ Largest a m ∧
    s = scaleOf m ∧ z.length = 32 ∧ ∀ i < 32, ∃ b, Times (a.getD i 0) (2 ^ 23 * (254 - s)) b ∧ ToFp8 b (z.getD i 0)

/-- **The experts' results added**: each rounded to bf16, then added in f32 to those before it, from 0. -/
inductive Added : List Nat → Nat → Prop
  | nil : Added [] 0
  | snoc {vs v s a t} : Added vs s → Narrow v a → Plus s (2 ^ 16 * a) t → Added (vs ++ [v]) t

/-! ## What the program starts from -/

section
variable (S : Launches) (C : Calls)

/-- Byte `b` of memory `m` at the start, and the number in the four bytes from it. -/
def given (m b : Nat) : Nat := ((S.init m b).map Fin.val).getD 0
def word (m b : Nat) : Nat := ((List.range 4).map fun i => 256 ^ i * given S m (b + i)).sum

/-- The tensor cores take a tile's scales in turns, 128 rows at a time: where row `i`'s are. -/
def turn (i : Nat) : Nat := i / 128 * 128 + i % 32 * 4 + i / 32 % 4

/-- One matrix, or matrix `e` of several: number `q` of row `h`, and the scale of the `c`th 32 of them, all as bits; `n` rows by `m`. FP4 numbers lie two to a byte. -/
def byteAt (mem m h q : Nat) : Nat := given S mem (h * m + q)
def nibbleAt (mem n m e h q : Nat) : Nat := given S mem ((e * n + h) * (m / 2) + q / 2) / 16 ^ (q % 2) % 16
def scaleAt (mem n m e h c : Nat) : Nat := given S mem (4 * ((e * (m / 128) + c / 4) * n + turn h) + c % 4)

/-- **An expert's work on a row**: its matrices' type; the row and the row's weight; the first matrix and the second; and the scales of all three, as bits. -/
structure Work where
  type : Float.Fmt
  row : Nat → Nat
  rowScale : Nat → Nat
  weight : Nat
  first : Nat → Nat → Nat
  firstScale : Nat → Nat → Nat
  second : Nat → Nat → Nat
  secondScale : Nat → Nat → Nat

/-- In call `j`, rank `r`'s tensor `x`. -/
def tensor (j r : Nat) (x : Arr) : Nat := own (kernel j r) x.nth

/-- What the shared expert does for row `i` of rank `r`. It takes the row's scales from a second place, where they lie as the tensor cores take them, 256 places to a tile of 192 rows. The host writes the same scales to both; the contract does not ask it, and the kernel reads each where it stands. -/
def shared (j r i : Nat) : Work where
  type := e4m3
  row q := given S (source j r) (7168 * i + q)
  rowScale c := given S (source j r) (At.sharedScale - At.token + 4 * (138240 * (c / 4) + 256 * (i / 192) + turn (i % 192)) + c % 4)
  weight := one
  first := byteAt S (tensor j r .sharedFirst) 7168
  firstScale := scaleAt S (tensor j r .sharedFirstScale) 6144 7168 0
  second := byteAt S (tensor j r .sharedSecond) 3072
  secondScale := scaleAt S (tensor j r .sharedSecondScale) 7168 3072 0

/-- What expert `e` does for it, by the matrices on the expert's own rank, for the weight at place `p`. -/
def routed (j r i p e : Nat) : Work where
  type := e2m1
  row q := given S (source j r) (7168 * i + q)
  rowScale c := given S (source j r) (At.scale - At.token + 224 * i + c)
  weight := word S (source j r) (At.weight - At.token + 4 * (6 * i + p))
  first := nibbleAt S (tensor j (e / 48) .first) 6144 7168 (e % 48)
  firstScale := scaleAt S (tensor j (e / 48) .firstScale) 6144 7168 (e % 48)
  second := nibbleAt S (tensor j (e / 48) .second) 7168 3072 (e % 48)
  secondScale := scaleAt S (tensor j (e / 48) .secondScale) 7168 3072 (e % 48)

/-- **A row's work**: the shared expert's, then the others' by their places. A padding row has the first alone. -/
def works (j r i : Nat) : List Work :=
  shared S j r i :: ((List.range 6).filter fun p => C.expert j r i p < 384).map fun p => routed S j r i p (C.expert j r i p)

end

/-! ## An expert's result, bit for bit -/

namespace Work
variable (W : Work)

def firstSum (h : Nat) : Option Nat := product W.type 7168 (W.first h) (W.firstScale h) W.row W.rowScale
/-- Gates and values stand in it by turns of eight: where gate `q` is; its value is eight on. -/
def gate (q : Nat) : Nat := q / 8 * 16 + q % 8
/-- The second product, of the numbers between: `mid c` is their `c`th 32, with the scale. -/
def secondSum (mid : Nat → List Nat × Nat) (h : Nat) : Option Nat :=
  product W.type 3072 (W.second h) (W.secondScale h) (fun q => (mid (q / 32)).1.getD (q % 32) 0) fun c => (mid c).2

open Classical in
/-- **`out h` is the expert's number `h` for the row**, for some numbers between the products, each 32 of them allowed by their gates and values. None where a number that is not finite enters a product. -/
def Gives (out : Nat → Option Nat) : Prop :=
  ∃ mid : Nat → List Nat × Nat,
    (∀ c < 96, ∀ g u : List Nat, (List.range 32).mapM (fun q => W.firstSum (gate (32 * c + q))) = some g → (List.range 32).mapM (fun q => W.firstSum (gate (32 * c + q) + 8)) = some u →
      Inner g u W.weight (mid c).1 (mid c).2) ∧
    ∀ h, out h = if ∀ h' < 6144, (W.firstSum h').isSome then W.secondSum mid h else none

/-! ## The exact layer, and the bound -/

noncomputable section
open Finset

/-- The real number that bits `w` stand for, and a number's size, by which the tensor cores line up their terms: its magnitude, but at least the smallest normal number of its format; nothing for a zero. -/
def value (f : Float.Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)
def size (f : Float.Fmt) (w : Nat) : ℝ := if value f w = 0 then 0 else max |value f w| (if f = e4m3 then 1 / 2 ^ 6 else 1)
/-- What a scale's byte stands for. -/
def scale (s : Nat) : ℝ := 2 ^ ((s : ℤ) - 127)

def x (q : Nat) : ℝ := value e4m3 (W.row q) * scale (W.rowScale (q / 32))
def xSize (q : Nat) : ℝ := size e4m3 (W.row q) * scale (W.rowScale (q / 32))
def w₁ (h q : Nat) : ℝ := value W.type (W.first h q) * scale (W.firstScale h (q / 32))
def w₁Size (h q : Nat) : ℝ := size W.type (W.first h q) * scale (W.firstScale h (q / 32))
def w₂ (h q : Nat) : ℝ := value W.type (W.second h q) * scale (W.secondScale h (q / 32))
def w₂Size (h q : Nat) : ℝ := size W.type (W.second h q) * scale (W.secondScale h (q / 32))
def w : ℝ := value f32 W.weight

/-- `g σ(g)`. -/
def silu (g : ℝ) : ℝ := g / (1 + Real.exp (-g))

/-- **Exactly**: number `h` of the first product; the gate and the value for number `q` between the products; that number; and the expert's result. -/
def sum₁ (h : Nat) : ℝ := ∑ q ∈ range 7168, W.w₁ h q * W.x q
def g (q : Nat) : ℝ := min (W.sum₁ (gate q)) 10
def u (q : Nat) : ℝ := max (-10) (min (W.sum₁ (gate q + 8)) 10)
def mid (q : Nat) : ℝ := W.w * silu (W.g q) * W.u q
def result (h : Nat) : ℝ := ∑ q ∈ range 3072, W.w₂ h q * W.mid q

/-- **How far a run may be from each of these.** The first product's number, once it is bf16: the rounding, and the tensor cores' sum, relative to its terms' total size. -/
def off₁ (h : Nat) : ℝ := |W.sum₁ h| / 2 ^ 8 + (∑ q ∈ range 7168, W.w₁Size h q * W.xSize q) / 2 ^ 11 + 1 / 2 ^ 133
/-- `g σ(g)`, whose slope is below 9/8, with the approximate instructions; and the number between the products before it is FP8. -/
def offSilu (q : Nat) : ℝ := 9 / 8 * W.off₁ (gate q) + (|silu (W.g q)| + 1) / 2 ^ 18
def offWide (q : Nat) : ℝ := |W.w| * ((|silu (W.g q)| + W.offSilu q) * (|W.u q| + W.off₁ (gate q + 8)) - |silu (W.g q)| * |W.u q|)
/-- The most that one of the 32 numbers which share `q`'s scale can be. -/
def most (q : Nat) : ℝ := (range 32).sup' ⟨0, by simp⟩ fun i => |W.mid (q / 32 * 32 + i)| + W.offWide (q / 32 * 32 + i)
/-- That number in FP8: a sixteenth of itself, and a little where it is small beside the largest of its 32. -/
def offMid (q : Nat) : ℝ := |W.mid q| / 16 + 17 / 16 * W.offWide q + W.most q / 2 ^ 17 + 1 / 2 ^ 32
/-- The second product's terms' total size, and the expert's result in bf16. -/
def bulk₂ (h : Nat) : ℝ := ∑ q ∈ range 3072, W.w₂Size h q * (|W.mid q| + W.offMid q + W.most q / 2 ^ 13 + 1 / 2 ^ 28)
def offResult (h : Nat) : ℝ := |W.result h| / 2 ^ 8 + 257 / 256 * (∑ q ∈ range 3072, |W.w₂ h q| * W.offMid q) + W.bulk₂ h / 2 ^ 13 + 1 / 2 ^ 133

/-- **What the bound asks of an expert's work**: no NaN among the numbers and scales, a finite weight within `2 ^ 20`, and sums that stay far from the largest f32. -/
structure Clear : Prop where
  row : ∀ q < 7168, (e4m3.ex false (W.row q)).fin = true ∧ W.rowScale (q / 32) < 255
  first : ∀ h < 6144, ∀ q < 7168, (W.type.ex false (W.first h q)).fin = true ∧ W.firstScale h (q / 32) < 255
  second : ∀ h < 7168, ∀ q < 3072, (W.type.ex false (W.second h q)).fin = true ∧ W.secondScale h (q / 32) < 255
  weight : (f32.ex false W.weight).fin = true ∧ |W.w| ≤ 2 ^ 20
  room : (∀ h < 6144, ∑ q ∈ range 7168, W.w₁Size h q * W.xSize q ≤ 2 ^ 100) ∧ ∀ h < 7168, W.bulk₂ h ≤ 2 ^ 100

/-- **The layer's number `h` for a row**, exact, and how far the output may be from it: its own rounding to bf16, and what its experts bring. -/
def layer (Ws : List Work) (h : Nat) : ℝ := (Ws.map (·.result h)).sum
def allowed (Ws : List Work) (h : Nat) : ℝ :=
  |layer Ws h| / 2 ^ 8 + 257 / 256 * (Ws.map (·.offResult h)).sum + (Ws.map fun W => |W.result h| + W.offResult h).sum / 2 ^ 21 + 1 / 2 ^ 133

end
end Work

/-! ## What a run leaves -/

section
variable (S : Launches) (C : Calls) {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)} (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- Byte `b` of memory `m`, for every launch that maps it. -/
def byte (m b : Nat) : Option Nat × Loc := (none, .heap m b)

/-- Write `e` is the last to byte `l`. -/
def Last (e : E) (l : Option Nat × Loc) : Prop := X.Writes e ∧ X.In e l ∧ ∀ e', X.In e' l → ¬X.co e e'

/-- The `n` bytes from `off` of memory `m` end as the number `v`. -/
def Leaves (m off n v : Nat) : Prop := ∀ b < n, ∃ e i y, Last X e (byte m (off + b)) ∧ (X.fp e)[i]? = some (byte m (off + b)) ∧ X.wv e = .num y ∧ bits y (8 * i) 8 = bits v (8 * b) 8

/-- **Row `i` of rank `r`'s output in call `j` is the layer's**: number by number its experts' results, added; left open where one of them is not finite. -/
def Row (j r i : Nat) : Prop :=
  ∃ outs, List.Forall₂ Work.Gives (works S C j r i) outs ∧ ∀ h < 7168, ∀ vs, outs.mapM (· h) = some vs → ∃ s y, Added vs s ∧ Narrow s y ∧ Leaves X (tensor j r .output) (2 * (7168 * i + h)) 2 y
/-- And its number `h` is close to the exact one. -/
def Close (j r i h : Nat) : Prop :=
  (∀ W ∈ works S C j r i, W.Clear) → ∃ y, Leaves X (tensor j r .output) (2 * (7168 * i + h)) 2 y ∧ (bf16.ex false y).fin = true ∧
    |Work.value bf16 y - Work.layer (works S C j r i) h| ≤ Work.allowed (works S C j r i) h

/-- **What the calls compute.** -/
structure Output : Prop where
  rows : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∀ i < n, Row S C X j r i ∧ ∀ h < 7168, Close S C X j r i h
  /-- Every byte of an output is a number that the program wrote, finite sums or not. -/
  whole : ∀ j n, C.rows[j]? = some n → ∀ r < 8, ∀ b < 2 * 7168 * n, ∃ e y, Last X e (byte (tensor j r .output) b) ∧ ¬X.IsInit e ∧ X.wv e = .num y
  /-- The ranks' words are as one more call finds them, and every byte of a buffer is a number: all that `Contract` asks of the buffers. -/
  words : ∀ r < 8, (∀ p ∈ after (C.before + C.rows.length), Leaves X r p.1 4 p.2) ∧ (∀ b, 28 ≤ b → b < At.words → Leaves X r b 1 0) ∧
    ∀ b < At.size, ∃ e y, Last X e (byte r b) ∧ X.wv e = .num y
  /-- In global memory only the buffers and the outputs are written. -/
  only : ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    (∃ r < 8, ∃ b < At.size, l = byte r b) ∨ ∃ j n, C.rows[j]? = some n ∧ ∃ r < 8, ∃ b < 2 * 7168 * n, l = byte (tensor j r .output) b

end

end Lachesis.MegaMoeEightGpus
