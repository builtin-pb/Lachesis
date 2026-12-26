import Kernels.MegaMoeEightGpus.Contract
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate

/-!
# Which row a lane fetches

An expert gets `c q` rows from rank `q`, `N` in all. The lane whose number among these is `p < N` finds a rank and a place among its rows by the loop at 595–616: the ranks that have rows left (`few` of them) give as many rows each as the one with the fewest has (`low`), in turns; if `p` is not among these, all this is taken away and the loop goes round. No run is spoken of: `seat c p` is what the loop finds, and `p ↦ seat c p` takes each of the `N` rows once. -/

namespace Lachesis.MegaMoeEightGpus.Arith
open Finset

/-- **Where the search stands** at 595: the rows that each rank has left, how many rounds of all ranks are behind, the lane's number from here. -/
@[ext] structure Seek where
  left : Fin 8 → Nat
  past : Nat
  num : Nat

/-- How many ranks have rows left (600). -/
def few (d : Fin 8 → Nat) : Nat := (univ.filter fun q => d q ≠ 0).card
/-- The fewest rows left where some are (601); where none are, a lane says 2 ^ 32 - 1 (596). -/
def low (d : Fin 8 → Nat) : Nat := univ.inf' ⟨0, mem_univ _⟩ fun q => if d q = 0 then 4294967295 else d q
/-- The rank with rows left that has `k` others before it (614). -/
def nth (d : Fin 8 → Nat) (k : Nat) : Fin 8 := ((List.finRange 8).filter fun q => d q ≠ 0).getD k 0

namespace Seek
/-- The loop ends here (604). -/
def Here (x : Seek) : Prop := x.num < low x.left * few x.left
instance (x : Seek) : Decidable x.Here := inferInstanceAs (Decidable (_ < _))
/-- Once round the loop (6487–6490). -/
def next (x : Seek) : Seek := if x.Here then x else ⟨fun q => x.left q - low x.left, x.past + low x.left, x.num - low x.left * few x.left⟩
/-- The rank and the place that the lane takes (606–616). -/
def found (x : Seek) : Fin 8 × Nat := (nth x.left (x.num % few x.left), x.num / few x.left + x.past)
end Seek

/-- The search for number `p` after `i` rounds. -/
def seek (c : Fin 8 → Nat) (p i : Nat) : Seek := Seek.next^[i] ⟨c, 0, p⟩
/-- **What the lane with number `p` fetches**: a rank, and which of its rows for the expert. -/
def seat (c : Fin 8 → Nat) (p : Nat) : Fin 8 × Nat := (seek c p 8).found

/-- The number of row `s` of rank `q`, as the turns go. -/
def turn (c : Fin 8 → Nat) (q : Fin 8) (s : Nat) : Nat := ∑ r, min (c r) s + (univ.filter fun r => r < q ∧ s < c r).card

theorem few_le (d : Fin 8 → Nat) : few d ≤ 8 := (card_filter_le _ _).trans (by simp)
theorem low_le {d : Fin 8 → Nat} {q : Fin 8} (h : d q ≠ 0) : low d ≤ d q := by
  have := inf'_le (s := univ) (fun q => if d q = 0 then 4294967295 else d q) (mem_univ q)
  rwa [ite_eq_right h] at this
/-- Where some rank has rows left, one has the fewest. -/
theorem low_is {d : Fin 8 → Nat} (h32 : ∀ q, d q < 2 ^ 32) {r : Fin 8} (hr : d r ≠ 0) : ∃ q, d q ≠ 0 ∧ low d = d q := by
  obtain ⟨q, -, h⟩ := exists_mem_eq_inf' (s := univ) ⟨(0 : Fin 8), mem_univ _⟩ fun q => if d q = 0 then 4294967295 else d q
  by_cases h0 : d q = 0
  · rw [ite_eq_left h0] at h
    have h1 := low_le hr; have h2 := h32 r
    exact ⟨r, hr, by unfold low at *; omega⟩
  · exact ⟨q, h0, by rw [ite_eq_right h0] at h; exact h⟩

/-- **The set bits of a ballot of ranks**: `fns` at `k + 1` is the rank with `k` before it. -/
theorem fns_ballot : ∀ v : Fin 8 → Bool, ∀ k < 8, k < (univ.filter fun q => v q).card → AluOp.apply .fns [∑ q, if v q then 2 ^ q.val else 0, 0, k + 1] = (((List.finRange 8).filter v).getD k 0).val ∧
    v (((List.finRange 8).filter v).getD k 0) = true ∧ (univ.filter fun r => r < ((List.finRange 8).filter v).getD k 0 ∧ v r).card = k := by decide +kernel
theorem popc_ballot : ∀ v : Fin 8 → Bool, AluOp.apply (.popc 32) [∑ q, if v q then 2 ^ q.val else 0] = (univ.filter fun q => v q).card := by decide +kernel
/-- The ballot of a warp of which lanes 0–7 vote. -/
theorem ballot_eight : ∀ v : Fin 8 → Bool, ((List.finRange 32).filter fun l => if h : l.val < 8 then v ⟨l.val, h⟩ else false).foldl (fun a l => a + 2 ^ l.val) 0 = ∑ q, if v q then 2 ^ q.val else 0 := by decide +kernel

theorem nth_is {d : Fin 8 → Nat} {k : Nat} (h : k < few d) : d (nth d k) ≠ 0 ∧ (univ.filter fun r => r < nth d k ∧ d r ≠ 0).card = k ∧ AluOp.apply .fns [∑ q, if d q ≠ 0 then 2 ^ q.val else 0, 0, k + 1] = (nth d k).val := by
  have h8 := few_le d
  have := fns_ballot (fun q => decide (d q ≠ 0)) k (by omega) (by simpa [few] using h)
  simp only [decide_eq_true_eq] at this
  exact ⟨this.2.1, this.2.2, this.1⟩

/-- What stays true round after round. -/
structure Seek.Of (c : Fin 8 → Nat) (p : Nat) (x : Seek) : Prop where
  left : ∀ q, x.left q = c q - x.past
  num : p = ∑ q, min (c q) x.past + x.num

variable {c : Fin 8 → Nat} {p : Nat} {x : Seek}

/-- `n` rounds of all ranks are `n` rows of each that has some, as long as all of these have so many. -/
theorem Seek.Of.stride (A : x.Of c p) {n : Nat} (hn : n ≤ low x.left) : ∑ q, min (c q) (x.past + n) = ∑ q, min (c q) x.past + n * few x.left := by
  rw [few, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have h1 := A.left q
  split_ifs with h
  · have := low_le h; omega
  · rw [not_not] at h; omega

theorem Seek.Of.next (A : x.Of c p) : x.next.Of c p := by
  unfold Seek.next
  split_ifs with h
  · exact A
  · unfold Seek.Here at h
    refine ⟨fun q => ?_, ?_⟩
    · show x.left q - low x.left = c q - (x.past + low x.left)
      have := A.left q; omega
    · show p = ∑ q, min (c q) (x.past + low x.left) + (x.num - low x.left * few x.left)
      rw [A.stride le_rfl]; have := A.num; omega

theorem seek_succ (c : Fin 8 → Nat) (p i : Nat) : seek c p (i + 1) = (seek c p i).next := Function.iterate_succ_apply' ..
theorem seek_of (c : Fin 8 → Nat) (p : Nat) : ∀ i, (seek c p i).Of c p
  | 0 => ⟨fun _ => rfl, by show p = ∑ q, min (c q) 0 + p; simp⟩
  | i + 1 => by rw [seek_succ]; exact (seek_of c p i).next

/-- What is searched for is among what is left. -/
theorem Seek.Of.less (A : x.Of c p) (h : p < ∑ q, c q) : x.num < ∑ q, x.left q := by
  have : ∑ q, c q = ∑ q, min (c q) x.past + ∑ q, x.left q := by rw [← sum_add_distrib]; exact sum_congr rfl fun q _ => by have := A.left q; omega
  have := A.num; omega

/-- **The loop ends**: at its eighth visit to 604 at the latest. -/
theorem seek_ends (h32 : ∀ q, c q < 2 ^ 32) (h : p < ∑ q, c q) : (seek c p 7).Here := by
  -- unless it has ended, some rank has the fewest rows left
  have some_ : ∀ i, ∃ q, (seek c p i).left q ≠ 0 ∧ low (seek c p i).left = (seek c p i).left q := fun i => by
    have A := seek_of c p i
    have h0 := A.less h
    obtain ⟨r, -, hr⟩ : ∃ r ∈ univ, (seek c p i).left r ≠ 0 := by by_contra h1; push Not at h1; rw [sum_eq_zero h1] at h0; omega
    exact low_is (fun q => by have := A.left q; have := h32 q; omega) hr
  have key : ∀ i, (seek c p i).Here ∨ few (seek c p i).left + i ≤ 8 := fun i => by
    induction i with
    | zero => right; exact few_le _
    | succ i ih =>
      rw [seek_succ]
      by_cases hh : (seek c p i).Here
      · left; rw [Seek.next, ite_eq_left hh]; exact hh
      right
      have ih := ih.resolve_left hh
      obtain ⟨q, h1, hq⟩ := some_ i
      rw [Seek.next, ite_eq_right hh]
      generalize seek c p i = y at *
      have : few (fun r => y.left r - low y.left) < few y.left := card_lt_card ⟨fun r hr => by simp only [mem_filter, mem_univ, true_and] at hr ⊢; omega, fun hs => by
        have := hs (show q ∈ univ.filter fun q => y.left q ≠ 0 by simpa using h1)
        simp only [mem_filter, mem_univ, true_and] at this; omega⟩
      show few (fun r => y.left r - low y.left) + (i + 1) ≤ 8
      omega
  refine (key 7).elim id fun h1 => ?_
  have h0 := (seek_of c p 7).less h
  obtain ⟨q, h2, hq⟩ := some_ 7
  generalize seek c p 7 = y at *
  -- one rank at most is left, so its rows are all that is left
  have h3 : ∀ r, r ≠ q → y.left r = 0 := fun r hr => by
    by_contra h3
    have : ({r, q} : Finset (Fin 8)) ⊆ univ.filter fun q => y.left q ≠ 0 := fun s hs => by
      rcases mem_insert.1 hs with rfl | hs
      · simpa using h3
      · rw [mem_singleton.1 hs]; simpa using h2
    have := card_le_card this
    rw [card_pair hr] at this; unfold few at h1; omega
  rw [sum_eq_single q (fun r _ hr => h3 r hr) (fun h => absurd (mem_univ q) h)] at h0
  have h4 : 1 ≤ few y.left := card_pos.2 ⟨q, by simpa using h2⟩
  show y.num < low y.left * few y.left
  rw [hq]; exact h0.trans_le (Nat.le_mul_of_pos_right _ h4)

/-- Where the loop ends is where the search stands after eight rounds. -/
theorem seek_stays {i : Nat} (h : (seek c p i).Here) : ∀ j, i ≤ j → seek c p j = seek c p i := fun j hj => by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [seek_succ, ih, Seek.next, ite_eq_left h]
/-- **What the lane finds when it leaves the loop**, whenever that is. -/
theorem seat_at (h32 : ∀ q, c q < 2 ^ 32) (h : p < ∑ q, c q) {i : Nat} (hi : (seek c p i).Here) : (seek c p i).found = seat c p := by
  have h7 := seek_ends h32 h
  unfold seat
  rw [seek_stays h7 8 (by decide)]
  rcases Nat.le_total i 7 with h1 | h1
  · rw [seek_stays hi 7 h1]
  · rw [seek_stays h7 i h1]

/-- **The row that the lane finds is one of that rank's, and it is the lane's turn's.** -/
theorem seat_is (h32 : ∀ q, c q < 2 ^ 32) (h : p < ∑ q, c q) : (seat c p).2 < c (seat c p).1 ∧ turn c (seat c p).1 (seat c p).2 = p := by
  have h7 := seek_ends h32 h
  have A := seek_of c p 7
  rw [← seat_at h32 h h7]
  generalize seek c p 7 = y at *
  unfold Seek.Here at h7
  have h1 : 0 < few y.left := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h7; omega
  have h2 : y.num / few y.left < low y.left := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨n1, n2, -⟩ := nth_is (Nat.mod_lt y.num h1)
  unfold Seek.found
  generalize nth y.left (y.num % few y.left) = q at *
  refine ⟨by have := A.left q; have := low_le n1; show y.num / few y.left + y.past < c q; omega, ?_⟩
  show ∑ r, min (c r) (y.num / few y.left + y.past) + (univ.filter fun r => r < q ∧ y.num / few y.left + y.past < c r).card = p
  rw [Nat.add_comm (y.num / few y.left), A.stride h2.le, show (univ.filter fun r => r < q ∧ y.past + y.num / few y.left < c r) = univ.filter fun r => r < q ∧ y.left r ≠ 0 from ?_, n2]
  · have := Nat.div_add_mod' y.num (few y.left); have := A.num; omega
  ext r
  simp only [mem_filter, mem_univ, true_and]
  have := A.left r
  generalize y.num / few y.left = z at *
  exact and_congr_right fun _ => ⟨fun h => by omega, fun h => by have := low_le h; omega⟩

attribute [local irreducible] seat turn
/-- **No two lanes fetch one row.** -/
theorem seat_inj (h32 : ∀ q, c q < 2 ^ 32) {p' : Nat} (h : p < ∑ q, c q) (h' : p' < ∑ q, c q) (e : seat c p = seat c p') : p = p' := by
  rw [← (seat_is h32 h).2, ← (seat_is h32 h').2, e]

/-- **Every row is fetched**: by the lane whose number is the row's turn. -/
theorem seat_onto (h32 : ∀ q, c q < 2 ^ 32) {q : Fin 8} {s : Nat} (hs : s < c q) : turn c q s < ∑ q, c q ∧ seat c (turn c q s) = (q, s) := by
  let f : Nat → (_ : Fin 8) × Nat := fun p => ⟨(seat c p).1, (seat c p).2⟩
  have into : ∀ p ∈ range (∑ q, c q), f p ∈ univ.sigma fun q => range (c q) := fun p hp => mem_sigma.2 ⟨mem_univ _, mem_range.2 (seat_is h32 (mem_range.1 hp)).1⟩
  have inj : Set.InjOn f (range (∑ q, c q)) := fun p hp p' hp' e => by
    have e : f p = f p' := e
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at e
    exact seat_inj h32 (mem_range.1 hp) (mem_range.1 hp') (Prod.ext e.1 e.2)
  obtain ⟨p, hp, e⟩ := surj_on_of_inj_on_of_card_le (fun p _ => f p) into (fun p p' hp hp' e => inj hp hp' e) (by rw [card_sigma]; simp) ⟨q, s⟩ (mem_sigma.2 ⟨mem_univ _, mem_range.2 hs⟩)
  have hp := mem_range.1 hp
  simp only [f, Sigma.mk.injEq, heq_eq_eq] at e
  have h1 : seat c p = (q, s) := Prod.ext e.1.symm e.2.symm
  have h2 := (seat_is h32 hp).2
  rw [h1] at h2
  rw [show turn c q s = p from h2]
  exact ⟨hp, h1⟩

/-- The product at 602 does not come round: a rank has 6 * 2,048 rows at most. -/
theorem low_mul (hc : ∀ q, c q ≤ 12288) (h : p < ∑ q, c q) (i : Nat) : low (seek c p i).left * few (seek c p i).left ≤ 98304 := by
  have A := seek_of c p i
  have h0 := A.less h
  obtain ⟨r, -, hr⟩ : ∃ r ∈ univ, (seek c p i).left r ≠ 0 := by by_contra h1; push Not at h1; rw [sum_eq_zero h1] at h0; omega
  have h1 : low (seek c p i).left ≤ 12288 := by have := low_le hr; have := A.left r; have := hc r; omega
  exact Nat.mul_le_mul h1 (few_le _)
end Lachesis.MegaMoeEightGpus.Arith
