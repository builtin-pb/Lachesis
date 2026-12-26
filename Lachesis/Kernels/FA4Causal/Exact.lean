import Kernels.FA4Causal.Contract
import Proofs.Kit.Value.Final
import Mathlib

/-!
# What the kernel computes

For query row `i` of a head, with `s` the softmax scale, over the keys `j` that the causal mask keeps,

    O[i] = Σ e^(s · Q[i]·K[j]) V[j] / Σ e^(s · Q[i]·K[j]),    L[i] = ln Σ e^(s · Q[i]·K[j]).

The mask aligns the last row of Q with the last row of K: row `i` keeps key `j` where `j + queries ≤ i + keys`, so with as many queries as keys the keys up to itself. `Close` says how far a run's numbers may be from these, reckoned over the reals from the numbers that are in Q, K and V: with `B` blocks of 128 keys visited, and `size` the largest magnitude that a row's exponents could have (the sum of the products' magnitudes, times `s · log₂ e`, since the kernel takes powers of two),

    |o − O| ≤ (9 / 2^10 + (B + size) / 2^17) · A + 5 B / 2^23 · M + 2^-134,
    |l − L| ≤ 1 / 2^13 + B / 2^19 + size / 2^18 + |L| / 2^22,

where `A` is the same weighted mean of the magnitudes in V's column, and `M` the greatest of them, but `2^-104` at least; in `size` a factor that is not zero counts as the least normal number at least (`charge`). Of the first bound the greatest part is `9 / 2^10`: two roundings to bf16, of the probabilities and of the result, are `8 / 2^10` of it. So with 8,192 keys, Q and K within 1 and the usual scale, an output is within 0.0095 of its column's greatest magnitude, and a log-sum-exp within 0.00031 and a rounding.

`Results.lean` proves it of this build. The bounds were first proved for the old text of this kernel, the B200's build, which takes powers of two by a polynomial that errs by some `2^-13.5`; this build takes them by `ex2.approx`, which errs by less than `2^-21`, and splits one fused operation of the log-sum-exp in two, which costs at most `size / 2^24`. So here they hold too.

**What the bound is against.** The host passes `s · log₂ e` as a float (parameter 9), and the reference uses that number as it is: its three roundings, of `s`, of `log₂ e` and of the product, move an exponent by at most `2^-22` of itself, which is not counted here. The bounds ask (`Moderate`) for at most `2^20` keys and `2^30` queries, a positive finite scale, and that every number of the three tensors is finite, in Q and K within `2^16` and in V within `2^15`: one infinity anywhere, and nothing is said of any row. They hold then for each row whose `size` is at most 1,024. Beyond, each run still leaves one word at each place; two runs might leave different ones.
-/

namespace Lachesis.FA4Causal
open Front
open Lachesis.Float (bf16 f32)

noncomputable section
variable (k : KLaunch) (d : KDecoded) (c : Call)

/-! ## The numbers in the inputs -/

/-- The byte at address `a` when the kernel starts. -/
def byte (a : Nat) : Nat := match (k.allocLoc 1 a).map (k.init d) with | some (.num v) => v | _ => 0

/-- The real number that bits `w` of a format stand for. -/
def value (f : Lachesis.Float.Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- The bits in row `r`, column `e` of an input, for head `h` of sequence `b`; and their value. -/
def bitsAt (x : Input) (r e h b : Nat) : Nat := let a := c.rowAt x r h b + 2 * e; byte k d a + 256 * byte k d (a + 1)
def number (x : Input) (r e h b : Nat) : ℝ := value bf16 (bitsAt k d c x r e h b)

/-- What the scores are multiplied by before the power of two: `s · log₂ e`, as the host rounds it. -/
def scale : ℝ := value f32 (k.arg 9)

/-! ## Exact attention -/

/-- How many keys row `i` keeps, the first ones: none where the queries outnumber the keys and the row lies above the first diagonal. -/
def kept (i : Nat) : Nat := min c.keys (i + c.keys + 1 - c.queries)

/-- A key's weight, `2 ^ (scale · Q[i]·K[j])`. -/
def weight (i j h b : Nat) : ℝ := 2 ^ (scale k * ∑ e ∈ Finset.range c.dim, number k d c .q i e h b * number k d c .k j e h b)

/-- The mean of `v` over the kept keys, by their weights. -/
def mean (i h b : Nat) (v : Nat → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (kept c i), weight k d c i j h b * v j) / ∑ j ∈ Finset.range (kept c i), weight k d c i j h b

/-- **The output and the log-sum-exp**, exact. -/
def attention (i e h b : Nat) : ℝ := mean k d c i h b fun j => number k d c .v j e h b
def logSumExp (i h b : Nat) : ℝ := Real.log (∑ j ∈ Finset.range (kept c i), weight k d c i j h b)

/-! ## The bounds -/

/-- The greatest of `f 0`, ..., `f (n - 1)`; 0 for none. -/
def greatest (n : Nat) (f : Nat → ℝ) : ℝ := if h : (Finset.range n).Nonempty then (Finset.range n).sup' h f else 0

/-- A factor's magnitude as the tensor cores align it: a number that is not zero counts as the least normal one at least. -/
def charge (x : ℝ) : ℝ := if x = 0 then 0 else max |x| (1 / 2 ^ 126)

/-- The size of row `i`'s scores. -/
def size (i h b : Nat) : ℝ :=
  greatest (kept c i) fun j => scale k * max (1 / 2 ^ 126) (∑ e ∈ Finset.range c.dim, charge (number k d c .q i e h b) * charge (number k d c .k j e h b))

/-- The blocks of 128 keys that row `i`'s tile visits: those that its last row reaches, and one at least. -/
def visits (i : Nat) : Nat := max 1 ((min c.keys (256 * (i / 256 + 1) + c.keys - c.queries) + 127) / 128)

/-- The greatest magnitude in column `e` of V over the kept keys. -/
def column (i e h b : Nat) : ℝ := max (1 / 2 ^ 104) (greatest (kept c i) fun j => |number k d c .v j e h b|)

/-- **The words `o` and `l` that a run leaves are close to the exact numbers.** Where a row keeps no key the output is zero and the log-sum-exp minus infinity. -/
def Close (i e h b o l : Nat) : Prop :=
  let B : ℝ := visits c i
  if kept c i = 0 then (bf16.ex false o).fin ∧ value bf16 o = 0 ∧ l = 0xff800000
  else size k d c i h b ≤ 2 ^ 10 → (bf16.ex false o).fin ∧ (f32.ex false l).fin ∧
    |value bf16 o - attention k d c i e h b| ≤ (9 / 2 ^ 10 + (B + size k d c i h b) / 2 ^ 17) * mean k d c i h b (fun j => |number k d c .v j e h b|) + 5 * B / 2 ^ 23 * column k d c i e h b + 1 / 2 ^ 134 ∧
    |value f32 l - logSumExp k d c i h b| ≤ 1 / 2 ^ 13 + B / 2 ^ 19 + size k d c i h b / 2 ^ 18 + |logSumExp k d c i h b| / 2 ^ 22

/-- What the bounds ask of the call: at most `2^20` keys and `2^30` queries, a scale that is positive and finite, and numbers that are finite and not too large, so that no sum overflows. -/
structure Moderate : Prop where
  sizes : c.keys ≤ 2 ^ 20 ∧ c.queries ≤ 2 ^ 30
  scale : (f32.ex false (k.arg 9)).pos
  numbers : ∀ x, ∀ r < c.rows x, ∀ e < c.cols x, ∀ h < c.heads, ∀ b < c.batches,
    (bf16.ex false (bitsAt k d c x r e h b)).fin ∧ |number k d c x r e h b| ≤ if x = .v then 2 ^ 15 else 2 ^ 16

/-! ## What a run leaves -/

variable {E : Type} (X : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- At the end the `n` bytes from address `a` hold `v`, and no other number. -/
def Final (a n v : Nat) : Prop := ∃ ls, bytesAt k a n = some ls ∧ ∀ w, Ends X ls w ↔ w = v

/-- Where the output's number is, in column `e` of row `i`, and the row's log-sum-exp. -/
def outAt (i e h b : Nat) : Nat := c.out + 2 * (((b * c.queries + i) * c.heads + h) * c.dimV + e)
def lseAt (i h b : Nat) : Nat := c.lse + 4 * ((b * c.heads + h) * c.queries + i)

/-- **What a launch computes**: every number of the output and every log-sum-exp is one word at the end, close to the exact one; and no byte of global memory is written but theirs. -/
def Output : Prop :=
  (∀ i < c.queries, ∀ e < c.dimV, ∀ h < c.heads, ∀ b < c.batches, ∃ o l, Final k X (outAt c i e h b) 2 o ∧ Final k X (lseAt c i h b) 4 l ∧ (Moderate k d c → Close k d c i e h b o l)) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    (∃ j < c.outSize, k.allocLoc 1 (c.out + j) = some l) ∨ ∃ j < c.lseSize, k.allocLoc 1 (c.lse + j) = some l

end

end Lachesis.FA4Causal
