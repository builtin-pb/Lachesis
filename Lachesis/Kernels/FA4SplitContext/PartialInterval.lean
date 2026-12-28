import Kernels.FA4SplitContext.PartialAccounting
import Kernels.FA4Causal.CloseMove

/-! # A suffix of a split, viewed from any subsequent scaled reference

The first visited block may extend beyond n. A zero at each masked
position gives the same range sum as clipping the interval at n. -/

namespace Lachesis.FA4SplitContext.Partial
open Finset
open FA4Causal (value)
open FA4Causal.Near (Transport)
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

noncomputable def unscaled (t : Nat → ℝ) (n i : Nat) :=
  if i < n then (2:ℝ)^(t i) else 0

noncomputable def term (t : Nat → ℝ) (u : ℝ) (i : Nat) := (2:ℝ)^(t i)/(2:ℝ)^u

theorem unscaled_nonneg (t : Nat → ℝ) (n i : Nat) : 0 ≤ unscaled t n i := by
  unfold unscaled
  split <;> positivity

private theorem adjacent (f : Nat → ℝ) (b n k : Nat) :
    (∑ j ∈ Ico (b+k) n, f j) + (∑ i ∈ range k, if b+i < n then f (b+i) else 0) =
    ∑ j ∈ Ico b n, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,←ih]
    by_cases next : b+k < n
    · rw [if_pos next,sum_eq_sum_Ico_succ_bot next f,Nat.add_succ]
      ring
    have end' : n ≤ b+k+1 := by omega
    rw [if_neg next,Nat.add_succ,Ico_eq_empty_of_le end',
      Ico_eq_empty_of_le (not_lt.mp next),sum_empty,add_zero]

theorem interval_mass (t : Nat → ℝ) (u : ℝ) (b n : Nat) :
    (∑ j ∈ Ico (b+64) n, term t u j) +
      (∑ i ∈ range 64, unscaled t n (b+i)/(2:ℝ)^u) =
    ∑ j ∈ Ico b n, term t u j := by
  simpa only [unscaled,term,ite_div,zero_div] using adjacent (term t u) b n 64

theorem interval_value (t v : Nat → ℝ) (u : ℝ) (b n : Nat) :
    (∑ j ∈ Ico (b+64) n, term t u j*v j) +
      (∑ i ∈ range 64, unscaled t n (b+i)/(2:ℝ)^u*v (b+i)) =
    ∑ j ∈ Ico b n, term t u j*v j := by
  simpa only [unscaled,term,ite_div,zero_div,ite_mul,zero_mul] using
    adjacent (fun j => term t u j*v j) b n 64

def Against (t : Nat → ℝ) (V : Nat → Nat) (n b : Nat) (u z κ M l a : ℝ) :=
  Acc z κ M (∑ i ∈ Ico b n, term t u i)
    (∑ i ∈ Ico b n, term t u i * |b[V i]|)
    (∑ i ∈ Ico b n, term t u i * b[V i]) l a

/-- The finite words and attained reference are at the current cut.
The quantitative bound is universal in the remaining factors. -/
structure After (t : Nat → ℝ) (V : Nat → Nat) (s n b : Nat)
    (z κ M : ℝ) (r d a : Nat) : Prop where
  reference : FA4Causal.Score s κ r
  attained : ∃ i ∈ Ico b n, |v[s]*v[r]-t i| ≤ 120/2^24*κ
  sum : (f32.ex false d).fin
  out : (f32.ex false a).fin
  later : ∀ u ρ, |u| ≤ κ → Transport (u-v[s]*v[r]) ρ →
    Against t V n b u z κ M (ρ*v[d]) (ρ*v[a])

end Lachesis.FA4SplitContext.Partial
