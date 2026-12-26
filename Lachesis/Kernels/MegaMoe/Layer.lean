import Kernels.MegaMoe.Contract

/-!
# What the layer computes

Every complete execution of every launch that `Contract` admits computes the layer. For a row `x` of weight `w` that goes to expert `e`,

    y = W₂[e] · a(W₁[e] · x, w),    a(g, u, w) = w · g · sigmoid(g) · u, rounded to FP8 with one scale to 32 numbers,

and a padding row's output is zero. `Output` says it number by number: from which numbers each output is made, and by which instructions. A row's output depends on its own numbers, weight and expert alone: not on the other rows, nor on where in the pool the row was put, nor on which block took it. `Output` says besides that the launch leaves the buffer's words as the next one needs them, and writes nothing but the buffer and the output.

It is a relation, not a function: the kernel's `ex2.approx` may be two steps from the rounded result and `rcp.approx` one, either way and not always the same. So an execution settles the numbers between the products, each allowed by `Inner`, and its output follows from those.
-/

namespace Lachesis.MegaMoe
open Front Numerics

/-! ## The matrix products -/

/-- The tensor cores' path: FP8 weights by FP8 rows, a scale to each 32 terms, summed in f32. -/
def core : Key :=
  { instr := .tc, a := Float.e4m3, b := Float.e4m3, d := Float.f32, k := 32, arch := Env.b300, scale := some (.ue8m0, 32) }

/-- **One number of a product**: a row `w` of a matrix by a row `x`, 2,048 terms, 32 at a step from zero, each step with its two scales. None where a number that is not finite enters. -/
def product (w wScale x xScale : Nat → Nat) : Option Nat :=
  (List.range 64).foldlM (fun c q =>
    dot core blackwell [wScale q] [xScale q] ⟨(List.range 32).map fun j => w (32 * q + j), operand_length⟩ ⟨(List.range 32).map fun j => x (32 * q + j), operand_length⟩ c) 0

/-! ## The arithmetic between them, instruction by instruction

Each is a relation on bits, since PTX leaves a NaN's bits open. -/

def Widen (x y : Nat) : Prop := (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [x] y
def Narrow (x y : Nat) : Prop := (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [x] y
def Times (x y z : Nat) : Prop := (AluOp.flt .mul Float.f32 1 .rn false false).gives [x, y] z
def Plus (x y z : Nat) : Prop := (AluOp.flt .add Float.f32 1 .rn false false).gives [x, y] z
def Magnitude (x y : Nat) : Prop := (AluOp.flt .abs Float.f32 1 .rn false false).gives [x] y
/-- The larger of two floats: where one is a NaN, the other. -/
def Larger (x y z : Nat) : Prop := (AluOp.flt (.pick true false 2) Float.f32 1 .rn false false).gives [x, y] z
/-- To FP8 e4m3, a number too large giving the largest. -/
def ToFp8 (x y : Nat) : Prop := (AluOp.fcvt (.flt Float.f32) Float.e4m3 1 1 .rn false false true).gives [x] y

/-- `1.0`, and `log₂ e` rounded, as floats. -/
def one : Nat := 0x3F800000
def log2e : Nat := 0x3FB8AA3B

/-- **`a` is `w · g · sigmoid(g) · u`** as the kernel reckons it: gate `g` and value `u` rounded to bf16, the sigmoid `1 / (1 + 2 ^ (-g · log₂ e))` by the approximate power and reciprocal. -/
def Activated (g u w a : Nat) : Prop :=
  ∃ g₁ g₂ u₁ u₂ s p q r b c, Narrow g g₁ ∧ Widen g₁ g₂ ∧ Narrow u u₁ ∧ Widen u₁ u₂ ∧
    Times (g₂ ^^^ 2 ^ 31) log2e s ∧ Float.Holds .ex2 true [s] p ∧ Plus one p q ∧ Float.Holds .rcp true [q] r ∧
    Times g₂ r b ∧ Times b u₂ c ∧ Times c w a

/-- The largest magnitude among floats, NaNs passed over: found from 0, one at a time. -/
inductive Largest : List Nat → Nat → Prop
  | nil : Largest [] 0
  | cons {a as m b v} : Largest as m → Magnitude a b → Larger m b v → Largest (a :: as) v

/-- The scale for 32 numbers whose largest magnitude is `m`, a power of two by its biased exponent: the least that brings `m` to 448 or below, and at least `2 ^ -22`. -/
def scaleOf (m : Nat) : Nat := max ((m + (2 ^ 23 - 1) - 0x600000) % 2 ^ 32 / 2 ^ 23) 113 - 8

/-- **32 numbers between the products**: the bytes `z` and their scale `s`, from 32 gates and values and the row's weight. -/
def Inner (gate value : List Nat) (w : Nat) (z : List Nat) (s : Nat) : Prop :=
  ∃ a m, a.length = 32 ∧ (∀ i < 32, Activated (gate.getD i 0) (value.getD i 0) w (a.getD i 0)) ∧ Largest a m ∧
    s = scaleOf m ∧ z.length = 32 ∧ ∀ i < 32, ∃ b, Times (a.getD i 0) (2 ^ 23 * (254 - s)) b ∧ ToFp8 b (z.getD i 0)

/-- The output from the second product: to bf16, added to zero, and rounded again. -/
def Rounded (v y : Nat) : Prop := ∃ a b c, Narrow v a ∧ Widen a b ∧ Plus 0 b c ∧ Narrow c y

/-! ## The layer -/

section
variable (k : KLaunch) (d : KDecoded) (C : Call)

/-- The byte at address `a`, and the number in the four bytes from it, when the kernel starts. -/
def byte (a : Nat) : Nat := match (k.allocLoc 1 a).map (k.init d) with | some (.num v) => v | _ => 0
def number (a : Nat) : Nat := ((List.range 4).map fun b => 256 ^ b * byte k d (a + b)).sum

/-- In expert `e`'s matrix of `n` rows at `a`, number `j` of row `i`. -/
def entry (a n e i j : Nat) : Nat :=
  byte k d (a + ((strides C.halves n).2 * e + (strides C.halves n).1 * (i / (n / 2)) + 2048 * (i % (n / 2)) + j))
/-- In the scales at `s` beside it, that of 32 numbers of row `i`, the `c`th. The tensor cores take the rows' words in turns, 128 at a time. -/
def turn (i : Nat) : Nat := i / 128 * 128 + i % 32 * 4 + i / 32 % 4
def entryScale (s n e i c : Nat) : Nat := byte k d (s + 4 * ((e * 16 + c / 4) * n + turn i) + c % 4)

/-- The first product for row `i` at expert `e`: its `h`th number of 4,096. In the buffer the rows begin at byte 155,611,392 and their scales at 191,000,832. -/
def firstSum (e i h : Nat) : Option Nat :=
  product (entry k d C (Arr.first.addr k) 4096 e h) (entryScale k d (Arr.firstScale.addr k) 4096 e h)
    (fun j => byte k d (inBuffer k 155611392 + 2048 * i + j)) fun c => byte k d (inBuffer k 191000832 + 4 * (16 * i + c / 4) + c % 4)
/-- Gates and values stand in it by turns of eight: where gate `j` of the `c`th 32 is; its value is eight on. -/
def gate (c j : Nat) : Nat := let h := 32 * c + j; h / 8 * 16 + h % 8

/-- The second product, of the numbers between: `mid c` is their `c`th 32, with the scale. -/
def secondSum (e : Nat) (mid : Nat → List Nat × Nat) (h : Nat) : Option Nat :=
  product (entry k d C (Arr.second.addr k) 2048 e h) (entryScale k d (Arr.secondScale.addr k) 2048 e h) (fun j => (mid (j / 32)).1.getD (j % 32) 0) fun c => (mid c).2

variable {E : Type} (X : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- Write `w` is the last to byte `l`: what the kernel leaves there. -/
def Last (w : E) (l : Loc) : Prop := X.Writes w ∧ X.In w l ∧ ∀ w', X.In w' l → ¬X.co w w'

/-- The `n` bytes from address `a` end as the number `v`. -/
def Ends (a n v : Nat) : Prop := ∀ b < n, ∃ l w i x, k.allocLoc 1 (a + b) = some l ∧ Last k X w l ∧ (X.fp w)[i]? = some l ∧ X.wv w = .num x ∧ bits x (8 * i) 8 = bits v (8 * b) 8

/-- The `n` bytes from address `a` end as numbers: this launch's own, or, with `old`, also ones that it found. -/
def EndWritten (old : Bool) (a n : Nat) : Prop := ∀ b < n, ∃ l w x, k.allocLoc 1 (a + b) = some l ∧ Last k X w l ∧ X.wv w = .num x ∧ (X.IsInit w → old = true)

/-- **Row `i` of the output is the layer's**: zero for padding; else made from numbers `mid` between the products, each 32 of them allowed by the row's gates and values and its weight, which are in the buffer from byte 192,244,992 on. Where a number that is not finite enters a product, the row's values are left open. -/
def Row (i : Nat) : Prop :=
  if C.expert i < 16 then ∃ mid : Nat → List Nat × Nat,
    (∀ c < 64, ∀ g u : List Nat, (List.range 32).mapM (fun j => firstSum k d C (C.expert i) i (gate c j)) = some g → (List.range 32).mapM (fun j => firstSum k d C (C.expert i) i (gate c j + 8)) = some u →
      Inner g u (number k d (inBuffer k 192244992 + 4 * i)) (mid c).1 (mid c).2) ∧
    ∀ h < 2048, ∀ v, (∀ h' < 4096, (firstSum k d C (C.expert i) i h').isSome) → secondSum k d C (C.expert i) mid h = some v → ∃ y, Rounded v y ∧ Ends k X (Arr.output.addr k + 2 * (2048 * i + h)) 2 y
  else ∀ h < 2048, Ends k X (Arr.output.addr k + 2 * (2048 * i + h)) 2 0

/-- **What a launch computes**: every row of the layer, each byte of the output written by this launch; the buffer's words as one more launch leaves them, and a number in each of its bytes, so that the next launch finds what `Contract` asks; and no byte of global memory is written but the buffer's and the output's. -/
def Output : Prop :=
  (∀ i < rows k, Row k d C X i) ∧ EndWritten k X false (Arr.output.addr k) (Arr.output.size k) ∧ EndWritten k X true (Arr.buffer.addr k) (Arr.buffer.size k) ∧
  ((∀ w ∈ after (C.before + 1), Ends k X (inBuffer k w.1) 4 w.2) ∧ ∀ b, 28 ≤ b → b < 155357952 → Ends k X (inBuffer k b) 1 0) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    ∃ x : Arr, (x = .buffer ∨ x = .output) ∧ ∃ b < x.size k, k.allocLoc 1 (x.addr k + b) = some l

end

end Lachesis.MegaMoe
