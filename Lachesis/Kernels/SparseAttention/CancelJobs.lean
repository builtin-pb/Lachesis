import Kernels.SparseAttention.Cancel

/-! # The route supplied by a prefix of requests

Keep the words through the first failure. If the run stops sooner,
use a failed request with value zero as the next reply. -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {d : KDecoded} {xs : List Nat}

def replies (k : KLaunch) : List Nat → List Nat
  | [] => [0]
  | x::xs => if ((clcAnswer k.clusters x).bind id).isSome then x :: replies k xs else [x]

theorem jobs_replies (h : Setup k d) (r : Nat)
    (valid : ∀ x ∈ xs, (clcAnswer k.clusters x).isSome) :
    Jobs k r (replies k xs) := by
  induction xs generalizing r with
  | nil => exact .stop (by decide) (by simp [clcAnswer,clcSuccess])
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (valid x (.head _))
    have hx : x < 2^128 := by
      by_contra! hn
      simp only [clcAnswer, hn, ↓reduceIte, reduceCtorEq] at ha
    rw [replies, ha]
    cases a with
    | none => exact .stop hx ha
    | some j => exact .next hx ha (h.answer_yes ha).2.2.2.2 (ih j fun i hi => valid i (.tail _ hi))

theorem get_replies {i : Nat} (hi : i < (replies k xs).length) :
    (replies k xs)[i]? = some (xs.getD i 0) := by
  induction xs generalizing i with
  | nil =>
    have : i = 0 := by simp [replies] at hi; omega
    subst i
    rfl
  | cons x xs ih =>
    rw [replies] at hi ⊢
    split at hi
    · next yes =>
      rw [ite_eq_left yes]
      cases i with
      | zero => rfl
      | succ i => exact ih (by simpa using hi)
    · next no =>
      rw [ite_eq_right no]
      have : i = 0 := by simp at hi; omega
      subst i
      rfl

private theorem length_without (xs : List Nat) (s : Finset Nat)
    (distinct : xs.Pairwise fun x y => ∀ j,
      clcAnswer k.clusters x = some (some j) → clcAnswer k.clusters y ≠ some (some j))
    (inside : ∀ x ∈ xs, ∀ j, clcAnswer k.clusters x = some (some j) → j ∈ s) :
    (replies k xs).length ≤ s.card + 1 := by
  induction xs generalizing s with
  | nil => simp [replies]
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp distinct
    rw [replies]
    split
    · next yes =>
      obtain ⟨j,hj⟩ : ∃ j, clcAnswer k.clusters x = some (some j) := by
        rcases e : clcAnswer k.clusters x with _|(_|j) <;> simp [e] at yes ⊢
      have hmem := inside x (.head _) j hj
      have hlen := ih (s.erase j) tail (by
        intro y hy i he
        refine Finset.mem_erase.mpr ⟨?_, inside y (.tail _ hy) i he⟩
        intro eq
        exact apart y hy j hj (eq ▸ he))
      rw [Finset.card_erase_of_mem hmem] at hlen
      have := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [List.length_cons]
      omega
    · simp

theorem length_replies (h : Setup k d) {r : Nat} (hr : r < rows k)
    (distinct : xs.Pairwise fun x y => ∀ j,
      clcAnswer k.clusters x = some (some j) → clcAnswer k.clusters y ≠ some (some j))
    (other : ∀ x ∈ xs, clcAnswer k.clusters x ≠ some (some r)) :
    (replies k xs).length ≤ rows k := by
  have hm := Finset.mem_range.mpr hr
  have hl := length_without xs ((Finset.range (rows k)).erase r) distinct (by
    intro x hx j e
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (h.answer_yes e).2.2.2.2⟩
    rintro rfl
    exact other x hx e)
  rw [Finset.card_erase_of_mem hm, Finset.card_range] at hl
  omega

end Lachesis.SparseAttention
