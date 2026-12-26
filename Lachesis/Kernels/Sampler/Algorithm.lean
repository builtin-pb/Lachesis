import Kernels.Sampler.Contract

namespace Lachesis.Sampling
open Front
open Front.KLaunch (arg)

/-! ## What the kernel computes: one token drawn from each row, by rejection

A token is *kept* if fewer than `k` tokens of its row are more probable and those weigh less than `p` in total: top-k and
top-p together, ties kept. Rather than find the kept tokens, the kernel draws and checks. It holds an interval
`low … high`, first `0 … 1`: tokens at or below `low` are out. In each round it

1. draws a token at random among the *candidates*, those more probable than `low`, in proportion to their probabilities:
   the first at which their running sum passes a random fraction of their weight (`Scanned`);
2. weighs and counts the tokens more probable than the drawn one, and writes the drawn one if it is kept;
3. else moves `low` up, and perhaps `high` down, by whether the midpoint of the drawn one's probability and `high` would
   be kept (`narrowed`), and draws again from what is left.

Two things follow on a row that is no distribution, which nothing excludes. The first round takes the row to weigh 1: if
it weighs less, the last candidate also gets the draws that nothing covers; if more, tokens past a running sum of 1 are
not drawn in it. And when the interval closes (`high ≤ low`, as where a probability exceeds 1), the drawn token is
written, as valid, though it was not kept.

`Sampled` states this over the row's numbers, with every floating-point step named: a sum (`FloatSum`), a comparison
(`Less`), the random target (`Target`) and the midpoint (`Midpoint`). It says that a sum adds each of its numbers once,
not in which order, and nothing of rounding error, so not how near the draw comes to the exact distribution. The random
numbers are given exactly (`random`). -/

/-- `v` is what `.f32` operation `o`, rounded to nearest, can give on `xs`, subnormals flushed or not. A relation, since
PTX leaves a NaN's bits open. -/
def Rounded (o : Float.Arith) (xs : List Nat) (v : Nat) : Prop :=
  ∃ ftz, (AluOp.flt o Float.f32 1 .rn ftz false).gives xs v

/-- `x < y` of two floats, as the kernel's `setp` decides it: false of a NaN, a subnormal taken as 0. -/
def Less (x y : Nat) : Bool :=
  (⟨true, false, false, false⟩ : Float.Rel).holds ((Float.f32.ex true x).cmp (Float.f32.ex true y))

/-- **`v` is a floating-point sum of the numbers `xs`**: each added once, two partial sums at a time, in some order. -/
inductive FloatSum : List Nat → Nat → Prop
  | none : FloatSum [] 0
  | one (x : Nat) : FloatSum [x] x
  | add {xs ys zs : List Nat} {a b v : Nat} :
      FloatSum xs a → FloatSum ys b → Rounded .add [a, b] v → zs.Perm (xs ++ ys) → FloatSum zs v

/-- One round of the Philox4x32 generator on four 32-bit words, with the key's two. -/
def philoxRound : Nat × Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat := fun (k, l) (x, y, z, w) =>
  let (a, c) := (0xD2511F53 * x, 0xCD9E8D57 * z)
  ((c / 2 ^ 32) ^^^ y ^^^ k, c % 2 ^ 32, (a / 2 ^ 32) ^^^ w ^^^ l, a % 2 ^ 32)

/-- Philox4x32-10, ten rounds: the four random words for a 64-bit seed and a 128-bit counter. -/
def philox (seed counter : Nat) : List Nat :=
  let word := fun n i => bits n (32 * i) 32
  let (x, y, z, w) := (List.range 10).foldl (fun s i => philoxRound
      ((word seed 0 + i * 0x9E3779B9) % 2 ^ 32, (word seed 1 + i * 0xBB67AE85) % 2 ^ 32) s)
    (word counter 0, word counter 1, word counter 2, word counter 3)
  [x, y, z, w]

/-- **Random number `t` of output `b`**, 32 bits: number `offset + t` of the stream that cuRAND's generator gives for
`seed` and subsequence `b` (cuh:1238–1239). -/
def random (seed offset b t : Nat) : Nat :=
  (philox seed (2 ^ 64 * b + (offset + t) / 4)).getD ((offset + t) % 4) 0

/-- `u = q · r`, for `r` the random number `n` taken to a float in `(0, 1]`, `n / 2^32 + 1 / 2^33` in one rounding: the kernel
multiplies and then adds, and its product, by a power of two, is exact. -/
def Target (n q u : Nat) : Prop := ∃ x r,
  (AluOp.fcvt (.int 32 false) Float.f32 1 1 .rn false false false).gives [n] x ∧
    Rounded .fma [x, 0x2F800000, 0x2F000000] r ∧ Rounded .mul [q, r] u

/-- `m = (x + y) / 2`. -/
def Midpoint (x y m : Nat) : Prop := ∃ s, Rounded .add [x, y] s ∧ Rounded .mul [s, 0x3F000000] m

section
variable (P : Nat → Nat) (n k p : Nat)

/-- The tokens before `e` more probable than `x`, in order, `P j` being token `j`'s probability, a float. -/
def above (x e : Nat) : List Nat := (List.range e).filter fun j => Less x (P j)

/-- **The token drawn for target `u` among the candidates of `low`**, in a row of `n`. The scan reads 4096 tokens at a
time and stops after the first chunk `c` at which the candidates so far weigh more than `u`, or after the last. It
takes the first candidate of that chunk with whose weight the running sum passes `u`; where rounding leaves none, the
last candidate it has read; and none if it has read none. -/
def Scanned (low u : Nat) (s : Option Nat) : Prop := ∃ (total upTo : Nat → Nat) (c : Nat),
  let read := fun i => above P low (min n (4096 * (i + 1)))
  (∀ i, FloatSum ((read i).map P) (total i)) ∧ (∀ j, FloatSum ((above P low (j + 1)).map P) (upTo j)) ∧
  (c = 0 ∨ 4096 * c < n) ∧ (∀ i < c, ¬Less u (total i)) ∧ (Less u (total c) ∨ n ≤ 4096 * (c + 1)) ∧
  s = ((read c).find? fun j => Less u (total c) && decide (4096 * c ≤ j) && Less u (upTo j)).or (read c).getLast?

/-- The tokens more probable than `x` weigh `m`. -/
def Weight (x m : Nat) : Prop := FloatSum ((above P x n).map P) m

/-- **Probability `x` is kept**, `m` being the weight of the tokens more probable: they are fewer than `k` and weigh less
than `p`. -/
def Kept (x m : Nat) : Prop := (above P x n).length < k ∧ Less m p

open Classical in
/-- The next round's `low` and `high`, and the weight of its candidates, after a token of probability `x` was rejected:
`m` is the weight above `x`, `mid` the midpoint of `x` and `high`, `m'` the weight above it. If the midpoint is kept the
threshold lies between `x` and it; if not, above it. -/
noncomputable def narrowed (x high m mid m' : Nat) : Nat × Nat × Nat :=
  if Kept P n k p mid m' then (x, mid, m) else (mid, high, m')

/-- **From round `t` on, with interval `low … high` and candidates weighing `q`, the token written is `s`**, or none if
no candidate is left. `rand t` is the round's random number. -/
inductive Sampled (rand : Nat → Nat) : Nat → Nat × Nat × Nat → Option Nat → Prop
  /-- No candidate is left. -/
  | nothing {t low high q u} : Target (rand t) q u → Scanned P n low u none → Sampled rand t (low, high, q) none
  /-- The drawn token is kept. -/
  | kept {t low high q u s m} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → Kept P n k p (P s) m → Sampled rand t (low, high, q) (some s)
  /-- It is not, and the interval narrows to nothing: the drawn token is written all the same. -/
  | last {t low high q u s m mid m'} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → ¬Kept P n k p (P s) m → Midpoint (P s) high mid → Weight P n mid m' →
      ¬Less (narrowed P n k p (P s) high m mid m').1 (narrowed P n k p (P s) high m mid m').2.1 →
      Sampled rand t (low, high, q) (some s)
  /-- It is not, and the next round draws from the narrower interval. -/
  | again {t low high q u s m mid m' r} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → ¬Kept P n k p (P s) m → Midpoint (P s) high mid → Weight P n mid m' →
      Less (narrowed P n k p (P s) high m mid m').1 (narrowed P n k p (P s) high m mid m').2.1 →
      Sampled rand (t + 1) (narrowed P n k p (P s) high m mid m') r → Sampled rand t (low, high, q) r

end

variable (ℓ : KLaunch) (d : KDecoded)

/-- What output `b` is decided from, the launch's numbers: the probability of token `j` in its row, its row's `k` and
`p`, and its seed and offset, each from its tensor or, where none is passed, from the argument. -/
def prob (b j : Nat) : Nat := number ℓ d (probs ℓ + 4 * (V ℓ * row ℓ d b + j)) 4
def topK (b : Nat) : Nat := if topKs ℓ = 0 then arg ℓ 6 else number ℓ d (topKs ℓ + 4 * row ℓ d b) 4
def topP (b : Nat) : Nat := if topPs ℓ = 0 then arg ℓ 7 else number ℓ d (topPs ℓ + 4 * row ℓ d b) 4
def seed (b : Nat) : Nat := if seeds ℓ = 0 then arg ℓ 10 else number ℓ d (seeds ℓ + 8 * (arg ℓ 13 * b)) 8
def offset (b : Nat) : Nat := if offsets ℓ = 0 then arg ℓ 12 else number ℓ d (offsets ℓ + 8 * (arg ℓ 14 * b)) 8

/-- Where those numbers lie, and the row's own index, in the tensors passed: addresses and bytes. -/
def sources (b : Nat) : List (Nat × Nat) :=
  (probs ℓ + 4 * (V ℓ * row ℓ d b), 4 * V ℓ) ::
    ([(topKs ℓ, 4 * row ℓ d b, 4), (topPs ℓ, 4 * row ℓ d b, 4), (indices ℓ, 4 * b, 4),
      (seeds ℓ, 8 * (arg ℓ 13 * b), 8), (offsets ℓ, 8 * (arg ℓ 14 * b), 8)].filter (·.1 ≠ 0)).map
        fun (a, i, n) => (a + i, n)

variable {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- Location `l` is one of the bytes of `xs`, tensors given by their addresses and bytes. -/
def Among (xs : List (Nat × Nat)) (l : Loc) : Prop := ∃ x ∈ xs, ∃ j < x.2, ℓ.allocLoc 1 (x.1 + j) = some l

/-- The `n` bytes from `a` end as number `v`, written by one store of CTA `b`, which no write follows. -/
def Written (b a n v : Nat) : Prop := ∃ s, X.IsThread s ∧ X.Writes s ∧ X.ctaOf s = b ∧ X.wv s = .num v ∧
  ∀ j < n, ∃ l, ℓ.allocLoc 1 (a + j) = some l ∧ (X.fp s)[j]? = some l ∧ ∀ w, X.In w l → ¬X.co s w

/-- **What an execution computes.** Every byte of global memory that CTA `b` reads is the launch's own, and one of those
output `b` is decided from. CTA `b` writes the token sampled from them, starting from the interval `0 … 1` and
candidates weighing 1, and that it is valid; or, where no candidate is left, token 0 and that it is not. And the kernel
writes no other byte of global memory.

The token is stated for a vocabulary below `2^31`, a bound the host does not check. Past it, a 32-bit signed id names not
every token, and the kernel, which keeps the vocabulary's size as such an id for "none yet" (lines 233, 629–641), records
no draw below `2^31`, so it samples wrongly. The rest of the claim holds there too. -/
def Output : Prop :=
  (∀ r l, X.Reads r → X.In r l → X.space l = .global →
    Among ℓ (sources ℓ d (X.ctaOf r)) l ∧ ∃ w, X.IsInit w ∧ X.rf w l r) ∧
  (V ℓ < 2 ^ 31 → ∀ b < B ℓ, ∃ s,
    Sampled (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b) (random (seed ℓ d b) (offset ℓ d b) b)
      0 (0, 0x3F800000, 0x3F800000) s ∧
    Written ℓ X b (tokens ℓ + 4 * b) 4 (s.getD 0) ∧ Written ℓ X b (valid ℓ + b) 1 (if s.isSome then 1 else 0)) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global → Among ℓ (outputs ℓ) l

end Lachesis.Sampling
