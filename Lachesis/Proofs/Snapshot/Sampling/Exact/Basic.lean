import Proofs.Snapshot.Sampling.Drawn

/-!
# The same sampling in exact arithmetic

`Exact` is the kernel's rejection sampling over the real numbers its floats name: a round picks a token among candidates that
have every kept one, by where a random fraction of their mass falls, and writes it if it is kept. `Drawn'` is what the kernel
does, with every weight one function `wt` of the threshold. `exact_of_drawn`: what the kernel writes is what `Exact` writes, for
random fractions and a top-p off by at most `slack n`.
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

variable (P : Nat → Nat) (n k : Nat)

/-- **The kept tokens**: those of positive probability with fewer than `k` more probable tokens, which weigh less than `p`. -/
noncomputable def kept (p : ℝ) : Finset Nat := (Finset.range n).filter fun j => 0 < real (P j) ∧
  ((Finset.range n).filter fun i => real (P j) < real (P i)).card < k ∧ ∑ i ∈ (Finset.range n).filter fun i => real (P j) < real (P i), real (P i) < p

/-- **Token `j` is where fraction `r` of the mass of `C` falls**, in the order of ids. -/
def Picks (C : Finset Nat) (r : ℝ) (j : Nat) : Prop := j ∈ C ∧ ∑ i ∈ C.filter (· < j), real (P i) ≤ r * ∑ i ∈ C, real (P i) ∧
  r * ∑ i ∈ C, real (P i) < ∑ i ∈ C.filter (· ≤ j), real (P i)

/-- The two sums differ by the token's probability. -/
theorem sum_next {P : Nat → Nat} {C : Finset Nat} {j : Nat} (hj : j ∈ C) :
    ∑ i ∈ C.filter (· ≤ j), real (P i) = ∑ i ∈ C.filter (· < j), real (P i) + real (P j) := by
  have : C.filter (· ≤ j) = insert j (C.filter (· < j)) := by ext i; simp only [Finset.mem_filter, Finset.mem_insert, le_iff_eq_or_lt]; grind
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- **From round `t` on, exact arithmetic writes `s`**: each round picks from candidates that have all the kept tokens, by its own
random fraction, and writes the token picked if it is kept. -/
inductive Exact (p : ℝ) (r : Nat → ℝ) : Nat → Nat → Prop
  | write {t s C} : kept P n k p ⊆ C → Picks P C (r t) s → s ∈ kept P n k p → Exact p r t s
  | again {t s j C} : kept P n k p ⊆ C → Picks P C (r t) j → j ∉ kept P n k p → Exact p r (t + 1) s → Exact p r t s

end Lachesis.Samp
