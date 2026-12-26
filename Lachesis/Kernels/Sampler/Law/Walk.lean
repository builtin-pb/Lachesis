import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# How far the lengths between running sums are from the numbers summed

A token is drawn where the target falls between the greatest running sum before it and its own. Each running sum is its exact one, `S`, off by
an error `A` that changes little from token to token, and by at most `β` more. Then the lengths are off, all together, by the changes of
`A` and `2 β` a token (`walk`): that the sums need not grow with the tokens costs nothing.
-/
namespace Lachesis.Sampler

section
variable {w S A T M : Nat → ℝ} {cand : Nat → Prop} [DecidablePred cand] {β : ℝ} (hw : ∀ l, 0 ≤ w l) (none_ : ∀ l, ¬cand l → w l = 0)
  (hS : ∀ l, S (l + 1) = S l + w l) (hT : ∀ l, cand l → |T l - S (l + 1) - A (l + 1)| ≤ β) (hM : ∀ l, M (l + 1) = if cand l then max (M l) (T l) else M l)
include hw none_ hS hT hM

/-- **The steps of the running maximum `M`** at the tokens `K`, against the numbers `w`. -/
theorem walk (start : M 0 = S 0 + A 0) (β0 : 0 ≤ β) (K : Nat → Prop) [DecidablePred K] (sub : ∀ l, K l → cand l) (l : Nat) :
    ∑ i ∈ Finset.range l with K i, |M (i + 1) - M i - w i| + |M l - S l - A l| ≤
      2 * β * ((Finset.range l).filter K).card + ∑ i ∈ Finset.range l, |A (i + 1) - A i| + β := by
  suffices ∑ i ∈ Finset.range l with K i, |M (i + 1) - M i - w i| + max 0 (|M l - S l - A l| - β) ≤
      2 * β * ((Finset.range l).filter K).card + ∑ i ∈ Finset.range l, |A (i + 1) - A i| by
    have := le_max_right 0 (|M l - S l - A l| - β); linarith
  induction l with
  | zero => simp [start, β0]
  | succ l ih =>
    have step := hM l
    have s := hS l
    have w0 := hw l
    set g := M l - S l - A l with hg
    set α := A (l + 1) - A l with hα
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
    -- what the step costs, if it is counted, and leaves
    have key : (cand l → |M (l + 1) - M l - w l| + max 0 (|M (l + 1) - S (l + 1) - A (l + 1)| - β) ≤ 2 * β + |α| + max 0 (|g| - β)) ∧
        max 0 (|M (l + 1) - S (l + 1) - A (l + 1)| - β) ≤ |α| + max 0 (|g| - β) := by
      have a1 := neg_abs_le g
      have a2 := le_abs_self g
      have a3 := neg_abs_le α
      have a4 := le_abs_self α
      have a5 := le_max_left 0 (|g| - β)
      have a6 := le_max_right 0 (|g| - β)
      by_cases c : cand l
      · rw [ite_eq_left c] at step
        obtain ⟨t1, t2⟩ := abs_le.mp (hT l c)
        rcases le_total (M l) (T l) with h | h
        · rw [max_eq_right h] at step
          have small : |M (l + 1) - S (l + 1) - A (l + 1)| - β ≤ 0 := by rw [step]; linarith [hT l c]
          rw [max_eq_left small]
          refine ⟨fun _ => ?_, by linarith⟩
          have : |M (l + 1) - M l - w l| ≤ 2 * β + |α| + max 0 (|g| - β) := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · rw [max_eq_left h] at step
          have cost : |M (l + 1) - M l - w l| = w l := by rw [step, sub_self, zero_sub, abs_neg, abs_of_nonneg w0]
          have here : M (l + 1) - S (l + 1) - A (l + 1) = g - w l - α := by rw [step, s, hg, hα]; ring
          have low : -β ≤ g - w l - α := by rw [← here, step]; linarith
          rw [cost, here]
          constructor
          · intro _
            rcases abs_cases (g - w l - α) with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases max_cases 0 (|g - w l - α| - β) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] <;>
              first | linarith | (rw [e]; linarith)
          · refine max_le (by positivity) ?_
            rcases abs_cases (g - w l - α) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      · rw [ite_eq_right c] at step
        have here : M (l + 1) - S (l + 1) - A (l + 1) = g - α := by rw [step, s, none_ l c, hg, hα]; ring
        rw [here]
        refine ⟨fun h => absurd h c, max_le (by positivity) ?_⟩
        rcases abs_cases (g - α) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
    split
    · next h =>
      rw [Finset.sum_insert (by simp), Finset.card_insert_of_notMem (by simp)]
      have := key.1 (sub l h)
      push_cast
      linarith
    · have := key.2
      linarith

end

/-- What a quantity that holds for `k` tokens at a time is after the first `l`, 0 at first. -/
def held (k : Nat) (e : Nat → ℝ) (l : Nat) : ℝ := if l = 0 then 0 else e ((l - 1) / k)

/-- **Its changes are at most twice its sizes**, the last one still to come. -/
theorem held_le {k : Nat} (hk : 0 < k) (e : Nat → ℝ) (L : Nat) :
    ∑ i ∈ Finset.range (k * L), |held k e (i + 1) - held k e i| + |held k e (k * L)| ≤ 2 * ∑ t ∈ Finset.range L, |e t| := by
  induction L with
  | zero => simp [held]
  | succ L ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have inside : ∀ i ≤ k, held (k + 1) e ((k + 1) * L + i + 1) = e L := fun i hi => by
      rw [held, ite_eq_right (by omega), Nat.add_sub_cancel, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have rest : ∑ i ∈ Finset.range k, |held (k + 1) e ((k + 1) * L + (i + 1) + 1) - held (k + 1) e ((k + 1) * L + (i + 1))| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.mp hi
        rw [inside _ (by omega), ← Nat.add_assoc, inside _ (by omega), sub_self, abs_zero]
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ' _ k, Finset.sum_range_succ (fun t => |e t|), rest, Nat.add_zero, inside 0 (by omega),
      show (k + 1) * L + k.succ = (k + 1) * L + k + 1 from rfl, inside k le_rfl]
    have := abs_sub (e L) (held (k + 1) e ((k + 1) * L))
    simp only [Nat.succ_eq_add_one, Nat.add_zero] at ih ⊢
    linarith

/-- A sum of what holds for `k` at a time. -/
theorem sum_held {k : Nat} (hk : 0 < k) (e : Nat → ℝ) (L : Nat) : ∑ t ∈ Finset.range (k * L), e (t / k) = k * ∑ w ∈ Finset.range L, e w := by
  induction L with
  | zero => simp
  | succ L ih =>
    have here : ∑ i ∈ Finset.range k, e ((k * L + i) / k) = k * e L := by
      rw [Finset.sum_congr rfl fun i hi => by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (Finset.mem_range.mp hi), Nat.add_zero]]; simp
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, here]

end Lachesis.Sampler
