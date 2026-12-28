import Kernels.FA4SplitContext.Schedule

/-! # Inclusive scans in forward and combine

At a stride n each lane adds the lane n places to its left, or zero.
An arbitrary prefix function is the invariant, so the same proof covers
the suffix scan when the CTA asks for work again.
-/

namespace Lachesis.FA4SplitContext

def up (n : Nat) (v : Nat → Nat) (i : Nat) :=
  (if i < n then 0 else v (i-n)) + v i

private theorem double {P v : Nat → Nat} (n : Nat)
    (prev : ∀ i < 32, P (i+1) = P (i+1-n) + v i) :
    ∀ i < 32, P (i+1) = P (i+1-2*n) + up n v i := by
  intro i hi
  have a := prev i hi
  unfold up
  by_cases small : i < n
  · rw [if_pos small, zero_add, show i+1-2*n = i+1-n by omega]
    exact a
  · have b := prev (i-n) (by omega)
    rw [show i-n+1 = i+1-n by omega, show i+1-n-n = i+1-2*n by omega] at b
    rw [if_neg small, a, b, Nat.add_assoc]

theorem scanFive {P v : Nat → Nat} (z : P 0 = 0) (inc : ∀ i < 32, P (i+1) = P i + v i)
    {i : Nat} (hi : i < 32) : up 16 (up 8 (up 4 (up 2 (up 1 v)))) i = P (i+1) := by
  have q := double 16 (double 8 (double 4 (double 2 (double 1 inc)))) i hi
  rw [show i+1-2*16 = 0 by omega, z, Nat.zero_add] at q
  exact q.symm

/-- An active CTA needs the number of ends at or below its ticket.
There are at most four requests. The other lanes test the same final end. -/
theorem vote_popc {b : Nat} {ins : Offers} (hb : b ≤ 4)
    (hv : ∀ i : Fin 32, (ins i).any (·.arg != 0) = true ↔ i.val < b) :
    voteOf .ballot ins = 2^b - 1 ∧ (AluOp.popc 32).apply [voteOf .ballot ins] = b := by
  have e : (fun i : Fin 32 => (ins i).any (·.arg != 0)) = fun i => decide (i.val < b) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by simp only [hv, decide_eq_true_eq])
  simp only [voteOf]
  rw [e]
  interval_cases b <;> decide +kernel

end Lachesis.FA4SplitContext
