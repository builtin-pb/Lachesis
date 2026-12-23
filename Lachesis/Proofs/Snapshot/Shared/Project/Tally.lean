import Proofs.Snapshot.Shared.Project.Interval

/-!
# Counting selected instructions at a cut

The count is also a complete index. Distinct occurrences carry
distinct ordinals, and every smaller ordinal has a witness on the tape.
-/
namespace Lachesis.Project

def tally (hit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => tally hit i + (hit i).toNat

namespace tally
variable {hit : Nat → Bool} {i j k n : Nat}

theorem mono (hit : Nat → Bool) : Monotone (tally hit) :=
  monotone_nat_of_le_succ fun i => by rw [tally]; exact Nat.le_add_right _ _

theorem strict (step : hit i) (lt : i < j) : tally hit i < tally hit j := by
  have := mono hit (show i+1 ≤ j from lt)
  rw [tally,step,Bool.toNat_true] at this
  exact this

theorem unique (a : hit i) (b : hit j) (eq : tally hit i = tally hit j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact ((strict a lt).ne eq).elim
  · exact same
  exact ((strict b gt).ne eq.symm).elim

theorem prior (lt : n < tally hit i) : ∃ j < i, hit j ∧ tally hit j = n := by
  induction i with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ i ih =>
    by_cases prev : n < tally hit i
    · obtain ⟨j,hj,act,eq⟩ := ih prev
      exact ⟨j,by omega,act,eq⟩
    rw [tally] at lt
    cases h : hit i
    · rw [h,Bool.toNat_false] at lt; omega
    rw [h,Bool.toNat_true] at lt
    exact ⟨i,by omega,h,by omega⟩

/-- Labels need only be injective in the direction from a record
to its label. A claimed label at an unreached visit costs nothing. -/
theorem capacity {slots : Nat → Nat}
    (place : ∀ j < i, hit j → ∃ k < n, slots k = j) : tally hit i ≤ n := by
  classical
  have get (m : Fin (tally hit i)) : ∃ j : Fin n, tally hit (slots j) = m := by
    obtain ⟨j,hj,valid,eq⟩ := prior m.isLt
    obtain ⟨k,hk,rfl⟩ := place _ hj valid
    exact ⟨⟨k,hk⟩,eq⟩
  choose f ok using get
  have inj : Function.Injective f := by
    intro a b eq
    exact Fin.ext ((ok a).symm.trans (eq.symm ▸ ok b))
  simpa using Fintype.card_le_of_injective _ inj

/-- Every step between resets strictly advances a bounded rank.
The last record can itself be a fault, so we require a comparison
only between PCs of actual records. -/
theorem elapsed {cost limit : Nat} {fuel : Nat → Nat}
    (bounded : ∀ j < limit, fuel j < cost)
    (step : ∀ j, j+1 < limit → hit j = false → fuel j < fuel (j+1))
    (cap : tally hit limit ≤ n) : limit ≤ cost * (n+1) := by
  have earlier (j : Nat) (hj : j < limit) : j ≤ fuel j + cost * tally hit j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have prev := Nat.lt_of_succ_lt hj
      specialize ih prev
      rw [tally,Nat.mul_add]
      cases marked : hit j with
      | false =>
        rw [Bool.toNat_false,Nat.mul_zero]
        have := step j hj marked
        omega
      | true =>
        rw [Bool.toNat_true,Nat.mul_one]
        have := bounded j prev
        omega
  by_cases emp : limit = 0
  · rw [emp]; exact Nat.zero_le _
  have lt : limit - 1 < limit := by omega
  have c := bounded _ lt
  have b : tally hit (limit-1) ≤ n := (mono _ lt.le).trans cap
  have := Nat.mul_le_mul_left cost b
  have := earlier _ lt
  rw [Nat.mul_succ]
  omega

end tally
end Lachesis.Project
