import Kernels.SparseAttention.Spec
import Kernels.SparseAttention.Setup

/-! # Which cache row is in a stage

A gather owns four disjoint groups of four in a tile. When it skips, each of
those positions keeps its last fill at the same stage, three tiles back.
This never happens to a selected position. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {r t j : Nat}

theorem count_le : count k r ≤ 64 * tiles k r := by
  unfold tiles
  omega

theorem kept_iff {i : Nat} : i ∈ kept k r ↔ selected k r i = true := by
  simp [kept, selected]

theorem mem_tiles {i : Nat} (hi : i ∈ kept k r) : i/64 < tiles k r := by
  have h := kept_iff.mp hi
  simp [selected] at h
  have := count_le (k := k) (r := r)
  omega

/-- A skipped group contains no in-range physical index. -/
theorem skipped_out (h : pool k < 2^31) (hj : j < 64)
    (hs : skipped k r t (j/4%4) = true) : pool k ≤ slot k r (64*t+j) := by
  let i := j/16*4+j%4
  have hi : i ∈ List.range 16 := by rw [List.mem_range]; unfold i; omega
  have eq : 64*t + 4*(j/4%4) + 16*(i/4) + i%4 = 64*t+j := by unfold i; omega
  simp only [skipped, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  rcases hs.2 with a|a
  · have b := a i hi; rw [eq] at b; exact h.le.trans b
  · have b := a i hi; rw [eq] at b; exact b.1

theorem resident_current (hs : skipped k r t (j/4%4) = false) : resident k r t j = t := by
  simp [resident, List.range_succ, List.foldl_append, hs]

theorem resident_selected (h : pool k < 2^31) (hj : j < 64)
    (hs : selected k r (64*t+j) = true) : resident k r t j = t := by
  apply resident_current
  apply Bool.eq_false_iff.mpr
  exact fun hit => Nat.not_lt_of_ge (skipped_out h hj hit) (of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2)

/-- Skipping the current group just leaves the ring's previous occupant. -/
theorem resident_old (hs : skipped k r t (j/4%4) = true) :
    3 ≤ t ∧ resident k r t j = resident k r (t-3) j := by
  have ht : 2 < t := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
  obtain ⟨u,rfl⟩ : ∃ u, t = u+3 := ⟨t-3, by omega⟩
  refine ⟨by omega, ?_⟩
  have e₁ : (u+1)%3 ≠ (u+3)%3 := by omega
  have e₂ : (u+2)%3 ≠ (u+3)%3 := by omega
  have e₀ : (u+3)%3 = u%3 := by omega
  unfold resident
  rw [Nat.add_sub_cancel, List.range_succ, List.range_succ (n := u+2), List.range_succ (n := u+1)]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hs, Bool.not_true,
    Bool.and_false, beq_eq_false_iff_ne.mpr e₁, beq_eq_false_iff_ne.mpr e₂, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [e₀]

theorem resident_le (k : KLaunch) (r t j : Nat) : resident k r t j ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases hs : skipped k r t (j/4%4) with
    | false => exact (resident_current hs).le
    | true =>
      obtain ⟨ht,e⟩ := resident_old hs
      rw [e]
      exact (ih (t-3) (by omega)).trans (Nat.sub_le ..)

theorem operand_selected (d : KDecoded) (h : pool k < 2^31) (hj : j < 64)
    (hs : selected k r (64*t+j) = true) (e : Nat) :
    operand k d false r t j e = operand k d true r t j e := by
  simp [operand, hs, resident_selected h hj hs]

theorem Ordinary.physical {d : KDecoded} {g : Nat} (h : Ordinary k d r g)
    (ht : t < tiles k r) (hj : j < 64) {e : Nat} (he : e < 576) :
    finiteSmall (operand k d false r t j e) := by
  simp only [operand, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  apply h.2.2.2.2 _ _ e he
  have := resident_le k r t j
  split <;> omega

end Lachesis.SparseAttention
