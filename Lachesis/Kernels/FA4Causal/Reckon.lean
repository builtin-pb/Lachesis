import Kernels.FA4Causal.Exact
import Proofs.Kit.Value.Select

/-! # How the numbers of an output row come about, word by word

For one row of the output, one column `e`: what the kernel reckons from the words in Q, K and V to the two words that it stores, `Reckons`. No run is spoken of. Each step is an operation of the model on 32-bit words (`G` for an exact or rounded one, `Float.Holds` for an approximate one, `Dots` for sixteen products of a tensor core), so where the model leaves a word open (a NaN's bits, an approximation) it is open here.

The blocks of 128 keys are numbered from the last one down, `j = 0, 1, ...`; `m < 128` is a key in its block. Of block `j` the row keeps: the running maximum `top j` of the scores so far, or an older one that lies less than 8 (in the exponent) below it; `shift j`, minus that maximum times the softmax scale; the sum of the powers of two `sum j`, and of the powers times the values `out j`, both against that maximum. Where the maximum moves, both sums are scaled by `scale j`.
-/

namespace Lachesis.FA4Causal
open Front
open Lachesis.Float (bf16 f32 Arith)

/-! ## Operations on words -/

/-- `w` is what the operation gives on `xs` in single precision, rounded to nearest even. -/
abbrev G (o : Arith) (xs : List Nat) (w : Nat) : Prop := (AluOp.flt o f32 1 .rn false false).gives xs w = true
/-- `w` is `x` rounded to bf16. -/
abbrev Half (x w : Nat) : Prop := (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [x] w = true
def negInf : Nat := 0xff800000
def oneW : Nat := 0x3f800000

/-- The tensor cores' arithmetic for products of bf16 numbers added in single precision. -/
def tcKey : Numerics.Key := { instr := .tc, a := bf16, b := bf16, d := f32, k := 16, arch := Env.b300 }
/-- `w` is `c` and sixteen products, added in one go (any word where a number is not finite). -/
def Dots (a b : Nat → Nat) (c w : Nat) : Prop :=
  ∀ v, Numerics.dot tcKey Numerics.blackwell [] [] ⟨(List.range 16).map a, Numerics.operand_length⟩ ⟨(List.range 16).map b, Numerics.operand_length⟩ c = some v → w = v
/-- Eight times that: 128 products added to `c`. -/
def Eight (a b : Nat → Nat) (c w : Nat) : Prop :=
  ∃ r : Nat → Nat, r 0 = c ∧ r 8 = w ∧ ∀ i < 8, Dots (fun e => a (16 * i + e)) (fun e => b (16 * i + e)) (r i) (r (i + 1))

/-- `b` is `a` and the numbers `p`, one after the other. -/
inductive Adds : Nat → List Nat → Nat → Prop
  | nil {a} : Adds a [] a
  | cons {a p b c ps} : G .add [a, p] b → Adds b ps c → Adds a (p :: ps) c
/-- The sum of 128 numbers in the text's order: eight strands, each every eighth number, then the strands in pairs. An earlier sum `z` begins the first strand, and then a zero the second. -/
def Summed (z : Option Nat) (p : Nat → Nat) (w : Nat) : Prop :=
  ∃ (L : Nat → Nat) (u02 u46 u13 u57 v0 v1 : Nat),
    (∀ i < 8, match z, i with
      | some z, 0 => Adds z ((List.range 16).map fun k => p (8 * k)) (L 0)
      | some _, 1 => Adds 0 ((List.range 16).map fun k => p (8 * k + 1)) (L 1)
      | _, i => Adds (p i) ((List.range 15).map fun k => p (8 * (k + 1) + i)) (L i)) ∧
    G .add [L 0, L 2] u02 ∧ G .add [L 4, L 6] u46 ∧ G .add [L 1, L 3] u13 ∧ G .add [L 5, L 7] u57 ∧ G .add [u02, u46] v0 ∧ G .add [u13, u57] v1 ∧ G .add [v0, v1] w

/-- `m` is the greatest of the words `s`, where each is a finite number or minus infinity. -/
def Greatest (s : Set Nat) (m : Nat) : Prop := (∀ x ∈ s, Float.MaxInput x) → m ∈ s ∧ ∀ x ∈ s, (f32.ex false x).Below (f32.ex false m)
/-- The words of a block. -/
def words (x : Nat → Nat) : Set Nat := {w | ∃ m < 128, w = x m}
/-- `b` is `m`, but 0 for minus infinity. -/
def Centre (m b : Nat) : Prop := Float.MaxInput m → b = if m = negInf then 0 else m
/-- Not zero, and at least -8, as the text compares. -/
def nonzero (x : Nat) : Bool := (⟨true, false, true, false⟩ : Float.Rel).holds ((f32.ex false x).cmp (f32.ex false 0))
def near (z : Nat) : Bool := (⟨false, true, true, false⟩ : Float.Rel).holds ((f32.ex false z).cmp (f32.ex false 0xc1000000))
def below1 (x : Nat) : Bool := (⟨true, false, false, false⟩ : Float.Rel).holds ((f32.ex false x).cmp (f32.ex false oneW))

/-! ## A block of keys; `s` is the softmax scale, `x` the scores, minus infinity where the mask hides a key -/

/-- `c` is `-(s * b)`. -/
def Shifted (s b c : Nat) : Prop := ∃ y, G .mul [s, b] y ∧ G .sub [0, y] c
/-- The first block: the maximum, and the shift by it. -/
def Opens (s : Nat) (x : Nat → Nat) (top c : Nat) : Prop := Greatest (words x) top ∧ ∃ b, Centre top b ∧ Shifted s b c
/-- A later block: the maximum moves from `t` to the greatest so far, `n`, if that lies more than 8 above it (in the exponent); then `a` is the power of two by which the sums shrink, and else 1. -/
def Moves (s : Nat) (x : Nat → Nat) (t top a c : Nat) : Prop :=
  ∃ n b y z p ftz, Greatest (insert t (words x)) n ∧ Centre n b ∧ G .sub [t, b] y ∧ G .mul [s, y] z ∧ Float.Holds .ex2 ftz [z] p ∧
    (top, a) = (if near z then (t, oneW) else (n, p)) ∧ Shifted s (if near z then t else b) c
/-- The key's weight `p`, `2 ^ (s * x + c)`, and in bf16. -/
def Weighs (s c x p h : Nat) : Prop := ∃ e, G .fma [x, s, c] e ∧ Float.Holds .ex2 true [e] p ∧ Half p h
/-- The sum of a column times the scale; it may be left as it is where the scale is not below 1. -/
def Rescaled (a o w : Nat) : Prop := G .mul [o, a] w ∨ w = o ∧ below1 a = false

/-! ## A row -/

/-- What a row's registers and cells hold after each block. -/
structure RowTale where
  top : Nat → Nat
  shift : Nat → Nat
  scale : Nat → Nat
  sum : Nat → Nat
  out : Nat → Nat
  /-- The keys' weights, in single precision and in bf16. -/
  prob : Nat → Nat → Nat
  half : Nat → Nat → Nat

/-- `n` blocks with the scores `x` and the values `y` of one column of V. -/
structure RowTale.Row (w : RowTale) (s n : Nat) (x y : Nat → Nat → Nat) : Prop where
  first : Opens s (x 0) (w.top 0) (w.shift 0)
  next : ∀ j, j + 1 < n → Moves s (x (j + 1)) (w.top j) (w.top (j + 1)) (w.scale (j + 1)) (w.shift (j + 1))
  weigh : ∀ j < n, ∀ m < 128, Weighs s (w.shift j) (x j m) (w.prob j m) (w.half j m)
  sum0 : Summed none (w.prob 0) (w.sum 0)
  sums : ∀ j, j + 1 < n → ∃ v, G .mul [w.sum j, w.scale (j + 1)] v ∧ Summed (some v) (w.prob (j + 1)) (w.sum (j + 1))
  out0 : Eight (w.half 0) (y 0) 0 (w.out 0)
  outs : ∀ j, j + 1 < n → ∃ v, Rescaled (w.scale (j + 1)) (w.out j) v ∧ Eight (w.half (j + 1)) (y (j + 1)) v (w.out (j + 1))

/-- The end: the column's sum over the sum of the weights, in bf16; and `(s * top + log2 sum) * ln 2`, but minus infinity where no key was kept. -/
def Ends_ (s top sum out o l : Nat) : Prop :=
  (∃ r u, Float.Holds .rcp true [if nonzero sum then sum else oneW] r ∧ G .mul [out, r] u ∧ Half u o) ∧
  ∃ y g a h, G .mul [s, top] y ∧ Float.Holds .lg2 true [sum] g ∧ G .add [y, g] a ∧ G .mul [a, 0x3f317218] h ∧ l = if nonzero sum then h else negInf

/-! ## The row's place in the inputs -/

section
variable (k : KLaunch) (d : KDecoded) (c : Call)

/-- The blocks of 128 keys that the last row of row `i`'s tile reaches; none, or fewer, where the queries outnumber the keys. -/
def reachOf (i : Nat) : Int := min (((c.keys : Int) + 127) / 128) (((c.keys : Int) - c.queries + 256 * (i / 256 + 1 : Nat) + 127) / 128)
/-- Key `m` of block `j`. -/
def keyOf (i j m : Nat) : Int := 128 * (reachOf c i - 1 - j) + m
/-- The word that a copy brings: zero outside of the input. -/
def cell (x : Input) (r : Int) (e h b : Nat) : Nat := if 0 ≤ r ∧ r < c.rows x ∧ e < c.cols x then bitsAt k d c x r.toNat e h b else 0
/-- A score as the mask leaves it: keys behind the row's last are hidden, and there is none before the first. -/
def masked (i j m x : Nat) : Nat := if 0 ≤ keyOf c i j m ∧ keyOf c i j m < kept c i then x else negInf

/-- **Row `i` of head `h` of sequence `b`, column `e`**: from the words of the inputs to the words `o` of the output and `l` of the log-sum-exp. -/
def Reckons (i e h b o l : Nat) : Prop :=
  ∃ (X : Nat → Nat → Nat) (w : RowTale),
    (∀ j < visits c i, ∀ m < 128, Eight (fun f => cell k d c .q i f h b) (fun f => cell k d c .k (keyOf c i j m) f h b) 0 (X j m)) ∧
    w.Row (k.arg 9) (visits c i) (fun j m => masked c i j m (X j m)) (fun j m => cell k d c .v (keyOf c i j m) e h b) ∧
    Ends_ (k.arg 9) (w.top (visits c i - 1)) (w.sum (visits c i - 1)) (w.out (visits c i - 1)) o l
end
end Lachesis.FA4Causal
