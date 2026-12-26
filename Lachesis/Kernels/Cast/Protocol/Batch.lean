import Kernels.Cast.Protocol.Trace

/-! ## One more payment

The subsets below are taken from a single lap. Completions may reach
the word before it is armed. The common bound is the one expectation,
and the only way both counters vanish is to have paid every seat.
-/

namespace Lachesis.Protocol.Batch

open Finset

variable {A : Type} {b : Batch A} {c : Counter} {n : Nat} {s : Finset A} {i : A}

@[simp] theorem state_phase (b : Batch A) (c n s) : (b.state c n s).phase = n := by
  cases c <;> simp [state, Val.phase, BarState.phase]

theorem state_obj (b : Batch A) (c n s) : (b.state c n s).obj := by
  cases c <;> rfl

theorem arrivals_mono (b : Batch A) {s t} (h : s ⊆ t) : b.arrivals s ≤ b.arrivals t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

namespace Balanced

variable (h : b.Balanced c n)
include h

private theorem upper (hs : s ⊆ b.due) : b.balance s < 2^20 := by
  classical
  by_cases pos : ∃ j ∈ s, 0 < b.bytes j
  · obtain ⟨j, hj, hp⟩ := pos
    obtain ⟨lt, rest⟩ := h.charge j (hs hj) hp
    have nonpos : ∑ k ∈ s.erase j, b.bytes k ≤ 0 :=
      sum_nonpos fun k hk => rest k (hs (mem_erase.mp hk).2) (mem_erase.mp hk).1
    rw [balance, ← sum_erase_add _ _ hj]
    omega
  · have nonpos : b.balance s ≤ 0 :=
      sum_nonpos fun j hj => le_of_not_gt fun hp => pos ⟨j, hj, hp⟩
    omega

private theorem bounded (hs : s ⊆ b.due) : MbState.txOk (b.balance s) := by
  classical
  have pos := h.upper hs
  have neg := h.upper (sdiff_subset (s := b.due) (t := s))
  have eq : b.balance (b.due \ s) + b.balance s = 0 :=
    (sum_sdiff hs).trans h.settled
  simp only [MbState.txOk, decide_eq_true_eq]
  omega

private theorem no_cross {t : Finset A} (hs : s ⊆ t) (ht : t ⊆ b.due) :
    b.balance s ≤ 0 ∨ 0 ≤ b.balance t := by
  by_cases pos : ∃ i ∈ s, 0 < b.bytes i
  · obtain ⟨j, hj, hp⟩ := pos
    right
    rw [← h.settled]
    exact sum_le_sum_of_subset_of_nonpos ht fun i hi hn =>
      (h.charge j (ht (hs hj)) hp).2 i hi fun e => hn (e.symm ▸ hs hj)
  · exact .inl (sum_nonpos fun j hj => le_of_not_gt fun hp => pos ⟨j, hj, hp⟩)

private theorem complete (hs : s ⊆ b.due) (ha : b.arrivals s = b.arrivals b.due)
    (hz : b.balance s = 0) : s = b.due := by
  classical
  have diff : b.arrivals (b.due \ s) + b.arrivals s = b.arrivals b.due := sum_sdiff hs
  have zero : b.balance (b.due \ s) + b.balance s = 0 := (sum_sdiff hs).trans h.settled
  refine Subset.antisymm hs (fun i hi => ?_)
  by_contra missing
  have neg : b.balance (b.due \ s) < 0 := by
    apply sum_neg _ ⟨i, mem_sdiff.mpr ⟨hi, missing⟩⟩
    intro j hj
    refine (h.contributes j (mem_sdiff.mp hj).1).resolve_left ?_
    have small : b.weight j ≤ b.arrivals (b.due \ s) :=
      single_le_sum (f := b.weight) (fun _ _ => Nat.zero_le _) hj
    omega
  omega

/-- One physical update. The model's option is proved to succeed, even
for a completion that overtakes the expectation. The final update alone
starts a fresh lap. -/
theorem pay [DecidableEq A] (next : Batch A) (hs : s ⊆ b.due) (hi : i ∈ b.due) (new : i ∉ s) :
    (b.update c n i).eval (b.state c n s) = some
      (if insert i s = b.due then next.state c (n+1) ∅ else b.state c n (insert i s)) := by
  have sub := insert_subset hi hs
  have count := b.arrivals_mono sub
  have add : b.arrivals (insert i s) = b.arrivals s + b.weight i := by
    rw [arrivals, sum_insert new, add_comm]; rfl
  have tx : b.balance (insert i s) = b.balance s + b.bytes i := by
    rw [balance, sum_insert new, add_comm]; rfl
  cases c with
  | mbar k =>
    have size : b.arrivals b.due = k.val := h.count
    have delta : MbState.txOk (b.bytes i) := by
      simpa only [balance, sum_singleton] using h.bounded (singleton_subset_iff.mpr hi)
    have ok := h.bounded sub
    have cross := (h.no_cross (subset_insert i s) sub).imp_right (Or.inl (b := b.weight i < k.val - b.arrivals s))
    have good : b.weight i ≤ k.val - b.arrivals s ∧ MbState.txOk (b.bytes i) ∧
        MbState.txOk (b.balance s + b.bytes i) ∧
          (b.balance s ≤ 0 ∨ 0 ≤ b.balance s + b.bytes i ∨ b.weight i < k.val - b.arrivals s) := by
      rw [← tx]
      exact ⟨by omega, delta, ok, cross⟩
    have done : (k.val - b.arrivals s - b.weight i = 0 ∧ b.balance s + b.bytes i = 0) ↔
        insert i s = b.due := by
      constructor
      · rintro ⟨ha,hz⟩
        exact h.complete sub (by omega) (tx.trans hz)
      · intro eq
        rw [eq] at add tx
        exact ⟨by omega, tx.symm.trans h.settled⟩
    have emptyA : next.arrivals ∅ = 0 := sum_empty
    have emptyT : next.balance ∅ = 0 := sum_empty
    simp only [update, state, Upd.eval, Upd.mbStep, good, true_and, ↓reduceIte, MbState.step,
      Bool.and_eq_true, beq_iff_eq, done, emptyA, emptyT, Nat.sub_zero]
    split <;> simp [add, tx, Nat.sub_sub]
  | named f =>
    have zero : ∀ t ⊆ b.due, b.balance t = 0 :=
      fun _ ht => sum_eq_zero fun j hj => h.count.2 j (ht hj)
    have done : b.arrivals b.due ≤ b.arrivals s + b.weight i ↔ insert i s = b.due := by
      constructor
      · exact fun le => h.complete sub (by omega) (zero _ sub)
      · intro eq
        rw [eq] at add
        exact add.le
    have pos : 0 < b.arrivals (insert i s) := by
      have hp := h.contributes i hi
      have ht := h.count.2 i hi
      omega
    have form : b.arrivals s = 0 ∨ ((if b.arrivals s = 0 then 0 else f n), (none : Option AluOp)) =
        (f n, none) := by by_cases e : b.arrivals s = 0 <;> simp [e]
    have empty : next.arrivals ∅ = 0 := sum_empty
    simp only [update, state, Upd.eval, BarState.arrive, form, ↓reduceIte, done,
      empty, ite_eq_right pos.ne', List.replicate_succ']
    split <;> simp [add]

end Balanced
end Lachesis.Protocol.Batch
