import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Some gate is open

74 schedulers, 37 at home in each of two queues, draw tickets from four counters: 8 tasks of the first matrix and 4 of the second in each queue for each of `B` blocks of rows. Whoever holds a second ticket of block `b` waits at a gate until both first counters have passed `8 * b + 8`. No kernel is spoken of here: a scheduler is the list of the tickets that it was given, in the order in which its text asks for them. -/

namespace Lachesis.MegaMoe.Gate
open Finset

/-- A ticket: of the second matrix or not, the queue, the number. -/
abbrev Draw := Bool × Nat × Nat

/-- How many tasks a queue has. -/
def lim (B : Nat) (two : Bool) : Nat := if two then 4 * B else 8 * B

/-- The number of the warm-up's rounds (line 1242). -/
def warm (B : Nat) : Nat := min (if B ≤ 17 then 3 else (8 * B + 81) / 74 + 1) ((16 * B + 73) / 74)

/-- One turn at one matrix: the tickets drawn, and the one that is good. It asks at home, and in the other queue if the first answer is too large and there are 148 tasks or more. -/
inductive Turn (B h : Nat) (two : Bool) : List Draw → Option Nat → Prop
  | home {a} : a < lim B two → Turn B h two [(two, h, a)] (some a)
  | away {a b} : lim B two ≤ a → 148 ≤ 2 * lim B two → b < lim B two → Turn B h two [(two, h, a), (two, 1 - h, b)] (some b)
  | none {a} : lim B two ≤ a → 2 * lim B two < 148 → Turn B h two [(two, h, a)] none
  | both {a b} : lim B two ≤ a → 148 ≤ 2 * lim B two → lim B two ≤ b → Turn B h two [(two, h, a), (two, 1 - h, b)] none

/-- **What a scheduler at home in queue `h` has drawn when it begins a round**: `some n` with `n` first tasks to take before its next second one, `none` when the first tasks have run out. -/
inductive Did (B h : Nat) : Option Nat → List Draw → Prop
  | start : Did B h (some (warm B)) []
  | first {n l d a} : Did B h (some (n + 1)) l → Turn B h false d (some a) → Did B h (some n) (l ++ d)
  | out {n l d} : Did B h (some (n + 1)) l → Turn B h false d none → Did B h none (l ++ d)
  | second {l d a} : Did B h (some 0) l → Turn B h true d (some a) → Did B h (some 1) (l ++ d)
  | seconds {l d a} : Did B h none l → Turn B h true d (some a) → Did B h none (l ++ d)

/-- **A scheduler at rest** has drawn at the second matrix: it stands at the gate of block `c / 4` with ticket `c`, or has left. -/
def Rest (B h : Nat) (l : List Draw) (g : Option Nat) : Prop := ∃ φ l' d, (φ = some 0 ∨ φ = none) ∧ Did B h φ l' ∧ Turn B h true d g ∧ l = l' ++ d

/-- The tickets of one matrix below a number, in both queues. -/
def upto (two : Bool) (m : Nat) : Finset Draw := {two} ×ˢ range 2 ×ˢ range m
theorem mem_upto {two : Bool} {m : Nat} {x : Draw} : x ∈ upto two m ↔ x.1 = two ∧ x.2.1 < 2 ∧ x.2.2 < m := by simp only [upto, mem_product, mem_singleton, mem_range]
/-- How many tickets of a set are in a list. -/
def got (X : Finset Draw) (l : List Draw) : Nat := l.countP (· ∈ X)
theorem got_append (X : Finset Draw) (l d : List Draw) : got X (l ++ d) = got X l + got X d := List.countP_append ..
theorem got_sum (X : Finset Draw) : ∀ l, got X l = ∑ x ∈ X, l.count x
  | [] => by simp [got]
  | y :: l => by
    have h := got_sum X l
    unfold got at *
    simp only [List.countP_cons, List.count_cons, sum_add_distrib, h, decide_eq_true_eq, beq_iff_eq, sum_ite_eq]

variable {B h : Nat} {l d : List Draw} {g : Option Nat} {two : Bool}

theorem Turn.good (T : Turn B h two d g) (hh : h < 2) {m : Nat} (hm : m ≤ lim B two) (hg : ∀ c, g = some c → m ≤ c) : got (upto two m) d = 0 := by
  cases T <;> simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at hg <;> simp [got, mem_upto] <;> omega
theorem Turn.one (T : Turn B h two d g) (hh : h < 2) : got (upto two (lim B two)) d = g.toList.length := by
  have : 1 - h < 2 := by omega
  cases T <;> rename_i a <;> simp only [got, mem_upto, List.countP_cons, List.countP_nil, true_and, hh, this, decide_eq_true_eq, Option.toList_some, Option.toList_none, List.length_singleton, List.length_nil] <;> split_ifs <;> omega
theorem Turn.other (T : Turn B h two d g) {m : Nat} : got (upto (!two) m) d = 0 := by
  cases T <;> simp [got, mem_upto]

/-- The first tasks are found to have run out. -/
def Gone (B h : Nat) (l : List Draw) : Prop := (∃ a, 8 * B ≤ a ∧ (false, h, a) ∈ l) ∧ (148 ≤ 16 * B → ∃ a, 8 * B ≤ a ∧ (false, 1 - h, a) ∈ l)

/-- **A scheduler that has always found a first task has one for each second and the warm-up's.** -/
theorem Did.count {φ : Option Nat} (D : Did B h φ l) (hh : h < 2) : match φ with
    | some n => got (upto false (8 * B)) l + n = warm B + got (upto true (4 * B)) l
    | none => Gone B h l := by
  induction D with
  | start => simp [got]
  | first _ T ih =>
    have h1 := T.one hh; have h2 := T.other (m := 4 * B)
    simp only [lim, Bool.false_eq_true, ite_false, Bool.not_false, Option.toList_some, List.length_singleton] at h1 h2
    simp only [got_append] at *; omega
  | second _ T ih =>
    have h1 := T.one hh; have h2 := T.other (m := 8 * B)
    simp only [lim, ite_true, Bool.not_true, Option.toList_some, List.length_singleton] at h1 h2
    simp only [got_append] at *; omega
  | out _ T ih =>
    simp only [Gone, List.mem_append]
    cases T with
    | none h1 h2 => simp only [lim, Bool.false_eq_true, ite_false] at h1 h2; exact ⟨⟨_, h1, .inr (.head _)⟩, fun h => by omega⟩
    | both h1 _ h3 => simp only [lim, Bool.false_eq_true, ite_false] at h1 h3; exact ⟨⟨_, h1, .inr (.head _)⟩, fun _ => ⟨_, h3, .inr (.tail _ (.head _))⟩⟩
  | seconds _ _ ih =>
    obtain ⟨⟨a, h1, h2⟩, h3⟩ := ih
    exact ⟨⟨a, h1, List.mem_append_left _ h2⟩, fun h => (h3 h).imp fun _ h => ⟨h.1, List.mem_append_left _ h.2⟩⟩

theorem Rest.count (R : Rest B h l g) (hh : h < 2) {b : Nat} (hb : b ≤ B) (hg : ∀ c, g = some c → 4 * b ≤ c) :
    warm B + got (upto true (4 * b)) l ≤ got (upto false (8 * B)) l ∨ Gone B h l := by
  obtain ⟨φ, l', d, hφ, D, T, rfl⟩ := R
  have h0 := D.count hh
  rcases hφ with rfl | rfl
  · left
    have h1 := T.good hh (m := 4 * b) (by simp only [lim, ite_true]; omega) hg
    have h2 := T.other (m := 8 * B)
    simp only [Bool.not_true] at h2
    have h3 : got (upto true (4 * b)) l' ≤ got (upto true (4 * B)) l' := List.countP_mono_left fun x _ hx => by
      simp only [decide_eq_true_eq, mem_upto] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩
    simp only [got_append] at *; omega
  · right
    obtain ⟨⟨a, h1, h2⟩, h3⟩ := h0
    exact ⟨⟨a, h1, List.mem_append_left _ h2⟩, fun h => (h3 h).imp fun _ h => ⟨h.1, List.mem_append_left _ h.2⟩⟩

/-- Its home's second counter has passed the lowest gate waited for. -/
theorem Rest.last (R : Rest B h l g) {b : Nat} (hb : b ≤ B) (hg : ∀ c, g = some c → 4 * b ≤ c) : ∃ a, 4 * b ≤ a ∧ (true, h, a) ∈ l := by
  obtain ⟨φ, l', d, -, -, T, rfl⟩ := R
  have key : ∀ {a}, (true, h, a) ∈ d → 4 * b ≤ a → ∃ a, 4 * b ≤ a ∧ (true, h, a) ∈ l' ++ d := fun h1 h2 => ⟨_, h2, List.mem_append_right _ h1⟩
  cases T with
  | home _ => exact key (.head _) (hg _ rfl)
  | away h1 | none h1 | both h1 => simp only [lim, ite_true] at h1; exact key (.head _) (by omega)

/-- Without stealing all its first tickets are from its home. -/
theorem Did.home {φ : Option Nat} (D : Did B h φ l) (hB : 16 * B < 148) : ∀ x ∈ l, x.1 = false → x.2.1 = h := by
  have key : ∀ {two d g}, Turn B h two d g → ∀ x ∈ d, x.1 = false → x.2.1 = h := fun T x hx h0 => by
    cases T with
    | home | none => rw [List.mem_singleton.1 hx]
    | away _ h2 | both _ h2 =>
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · rw [List.mem_singleton.1 hx] at h0; simp only at h0; subst h0; simp only [lim, Bool.false_eq_true, ite_false] at h2; omega
  induction D with
  | start => simp
  | _ => rename_i T ih; exact fun x hx => (List.mem_append.1 hx).elim (ih x) (key T x)

/-- **A gate is open.** Every scheduler is at rest, each counter has given 0, 1, 2, ... once each (`N` of them), and `c` is a ticket held of the lowest block that anybody waits for: both first counters have passed its gate. -/
theorem open_ {T : Fin 74 → List Draw} {G : Fin 74 → Option Nat} (R : ∀ s, Rest B (s.val % 2) (T s) (G s)) {N : Bool → Nat → Nat}
    (once : ∀ two, ∀ q < 2, ∀ c, ∑ s, (T s).count (two, q, c) = if c < N two q then 1 else 0)
    {s : Fin 74} {c : Nat} (hs : G s = some c) (least : ∀ s' c', G s' = some c' → c / 4 ≤ c' / 4) : ∀ q < 2, 8 * (c / 4) + 8 ≤ N false q := by
  intro q hq
  by_contra hN
  have two2 : ∀ s : Fin 74, s.val % 2 < 2 := fun s => Nat.mod_lt _ (by decide)
  have hc : c < 4 * B := by
    obtain ⟨_, _, _, -, -, h, -⟩ := R s
    rw [hs] at h; cases h <;> assumption
  generalize hb : c / 4 = b at *
  have hbB : b < B := by omega
  have hl : ∀ s' c', G s' = some c' → 4 * b ≤ c' := fun s' c' h => by have := least s' c' h; omega
  -- a ticket drawn is one of the counter's
  have below : ∀ {s x}, x ∈ T s → x.2.1 < 2 → x.2.2 < N x.1 x.2.1 := fun {s x} hx h2 => by
    by_contra h
    have h1 := once x.1 _ h2 x.2.2
    rw [ite_eq_right h, sum_eq_zero_iff] at h1
    exact List.count_eq_zero.1 (h1 s (mem_univ _)) hx
  -- how many of a set are drawn
  have all : ∀ X : Finset Draw, (∀ x ∈ X, x.2.1 < 2) → ∑ s, got X (T s) = (X.filter fun x => x.2.2 < N x.1 x.2.1).card := fun X hX => by
    simp only [got_sum]
    rw [sum_comm, card_filter]
    exact sum_congr rfl fun x hx => once x.1 _ (hX x hx) x.2.2
  by_cases h16 : 16 * B < 148
  · -- the home's warm-up claims every first task
    have h1 : ∀ s : Fin 74, (if s.val % 2 = q then warm B else 0) ≤ got ({false} ×ˢ {q} ×ˢ range (8 * B)) (T s) := fun s => by
      split_ifs with hsq
      swap; · exact Nat.zero_le _
      have h1 := ((R s).count (two2 s) hbB.le (hl s)).resolve_right fun ⟨⟨a, a1, a2⟩, _⟩ => by
        have := below a2 (two2 s); simp only [hsq] at this; omega
      obtain ⟨φ, l', d, -, D, U, e⟩ := R s
      generalize G s = g at U
      refine (Nat.le_trans (Nat.le_add_right _ _) h1).trans (List.countP_mono_left fun x hx h => ?_)
      simp only [decide_eq_true_eq, mem_upto, mem_product, mem_singleton, mem_range] at h ⊢
      refine ⟨h.1, ?_, h.2.2⟩
      rw [e] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (D.home h16 x hx h.1).trans hsq
      · cases U <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> (try rcases hx with rfl | rfl) <;> (try subst hx) <;> exact absurd h.1 (by simp)
    have h2 := sum_le_sum fun s (_ : s ∈ univ) => h1 s
    rw [all _ fun x hx => by simp only [mem_product, mem_singleton] at hx; omega] at h2
    have h3 : ({false} ×ˢ {q} ×ˢ range (8 * B) : Finset Draw).filter (fun x => x.2.2 < N x.1 x.2.1) ⊆ {false} ×ˢ {q} ×ˢ range (8 * b + 7) := fun x hx => by
      obtain ⟨hx, x4⟩ := mem_filter.1 hx
      simp only [mem_product, mem_singleton, mem_range] at hx ⊢
      rw [hx.1, hx.2.1] at x4; exact ⟨hx.1, hx.2.1, by omega⟩
    have h4 := h2.trans (card_le_card h3)
    have h5 : ∑ s : Fin 74, (if s.val % 2 = q then warm B else 0) = 37 * warm B := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      interval_cases q <;> decide
    simp only [card_product, card_singleton, card_range] at h4
    rw [h5] at h4
    unfold warm at h4
    split at h4 <;> omega
  · have h1 : ∀ s, warm B + got (upto true (4 * b)) (T s) ≤ got (upto false (8 * B)) (T s) := fun s => by
      refine ((R s).count (two2 s) hbB.le (hl s)).resolve_right fun ⟨⟨a, a1, a2⟩, a3⟩ => ?_
      obtain ⟨a', a4, a5⟩ := a3 (by omega)
      have b1 := below a2 (two2 s)
      have b2 := below a5 (show 1 - s.val % 2 < 2 by omega)
      simp only at b1 b2
      rcases (show q = s.val % 2 ∨ q = 1 - s.val % 2 by have := two2 s; omega) with h | h
      · rw [← h] at b1; omega
      · rw [← h] at b2; omega
    have h2 := sum_le_sum fun s (_ : s ∈ univ) => h1 s
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, all _ fun x hx => (mem_upto.1 hx).2.1, all _ fun x hx => (mem_upto.1 hx).2.1] at h2
    have h3 : ∀ p < 2, 4 * b ≤ N true p := fun p hp => by
      have h0 : (⟨p, by omega⟩ : Fin 74).val % 2 = p := Nat.mod_eq_of_lt hp
      obtain ⟨a, a1, a2⟩ := (R ⟨p, by omega⟩).last hbB.le (hl _)
      rw [h0] at a2
      have := below a2 hp
      simp only at this; omega
    have h4 : (upto true (4 * b)).filter (fun x => x.2.2 < N x.1 x.2.1) = upto true (4 * b) := filter_true_of_mem fun x hx => by
      obtain ⟨x1, x2, x3⟩ := mem_upto.1 hx
      rw [x1]; have := h3 _ x2; omega
    have h5 : (upto false (8 * B)).filter (fun x => x.2.2 < N x.1 x.2.1) ⊆ ({false} ×ˢ {q} ×ˢ range (8 * b + 7)) ∪ ({false} ×ˢ {1 - q} ×ˢ range (8 * B)) := fun x hx => by
      obtain ⟨hx, x4⟩ := mem_filter.1 hx
      obtain ⟨x1, x2, x3⟩ := mem_upto.1 hx
      simp only [mem_union, mem_product, mem_singleton, mem_range]
      rcases (show x.2.1 = q ∨ x.2.1 = 1 - q by omega) with h | h
      · left; rw [x1, h] at x4; exact ⟨x1, h, by omega⟩
      · exact .inr ⟨x1, h, x3⟩
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    rw [h4] at h2
    rw [smul_eq_mul, show (upto true (4 * b)).card = 8 * b by simp [upto]; omega] at h2
    have h2 := h2.trans h6
    simp only [card_product, card_singleton, card_range] at h2
    unfold warm at h2
    split at h2 <;> omega

/-- How often a list draws from one counter. -/
def from_ (two : Bool) (q : Nat) (l : List Draw) : Nat := l.countP fun x => x.1 = two ∧ x.2.1 = q
theorem from_append (q : Nat) (l d : List Draw) : from_ two q (l ++ d) = from_ two q l + from_ two q d := List.countP_append ..
theorem Turn.spent {kd : Bool} (T : Turn B h kd d g) (hh : h < 2) (q : Nat) : from_ two q d ≤ got (upto two (lim B two)) d + if kd = two ∧ g = Option.none then 1 else 0 := by
  by_cases h0 : kd = two
  · subst h0
    rw [T.one hh]
    have h1 : from_ kd q d ≤ 1 := by
      have : h ≠ 1 - h := by omega
      cases T <;> simp only [from_, List.countP_cons, List.countP_nil, true_and, decide_eq_true_eq] <;> split_ifs <;> omega
    cases g <;> simpa using h1
  · have h1 : from_ two q d = 0 := by cases T <;> simp [from_, h0]
    omega
theorem Did.spent {φ : Option Nat} (D : Did B h φ l) (hh : h < 2) (q : Nat) : from_ two q l ≤ got (upto two (lim B two)) l + if two = false ∧ φ = none then 1 else 0 := by
  induction D with
  | start => simp [from_]
  | out _ T ih => have := T.spent hh (two := two) q; rw [from_append, got_append]; cases two <;> simp_all <;> omega
  | _ => rename_i T ih; have := T.spent hh (two := two) q; rw [from_append, got_append]; simp only [reduceCtorEq, and_false, ite_false] at *; omega
/-- **A scheduler draws at most once from a counter for nothing.** -/
theorem Rest.spent (R : Rest B h l g) (hh : h < 2) (q : Nat) : from_ two q l ≤ got (upto two (lim B two)) l + 1 := by
  obtain ⟨φ, l', d, -, D, T, rfl⟩ := R
  have h1 := D.spent hh (two := two) q
  have h2 := T.spent hh (two := two) q
  rw [from_append, got_append]
  split_ifs at h1 h2 with h3 h4 h4 <;> first | omega | (rw [h3.1] at h4; cases h4.1)

/-- **No counter comes round**: where the answers begin again from 0 after 2 ^ 32, fewer than that are drawn. -/
theorem small {T : Fin 74 → List Draw} {G : Fin 74 → Option Nat} (hB : B ≤ 88) (R : ∀ s, Rest B (s.val % 2) (T s) (G s)) {N : Bool → Nat → Nat}
    (once : ∀ two, ∀ q < 2, ∀ c, ∑ s, (T s).count (two, q, c) = ((range (N two q)).filter fun n => n % 2 ^ 32 = c).card)
    (all : ∀ two, ∀ q < 2, N two q = ∑ s, from_ two q (T s)) : ∀ two, ∀ q < 2, N two q < 2 ^ 32 := by
  intro two
  have h1 : ∀ q < 2, N two q ≤ ∑ s, got (upto two (lim B two)) (T s) + 74 := fun q hq => by
    rw [all two q hq]
    refine (sum_le_sum fun s _ => (R s).spent (Nat.mod_lt _ (by decide)) q).trans ?_
    rw [sum_add_distrib]; simp
  have h2 : ∑ s, got (upto two (lim B two)) (T s) ≤ ∑ q ∈ range 2, lim B two * (N two q / 2 ^ 32 + 1) := by
    simp only [got_sum]
    rw [sum_comm, upto, sum_product, sum_singleton, sum_product]
    refine sum_le_sum fun q hq => ?_
    have h0 : ∑ _c ∈ range (lim B two), (N two q / 2 ^ 32 + 1) = lim B two * (N two q / 2 ^ 32 + 1) := by rw [sum_const, card_range, smul_eq_mul]
    rw [← h0]
    refine sum_le_sum fun c _ => ?_
    rw [once two q (mem_range.1 hq)]
    by_cases hc : c < 2 ^ 32
    · rw [← Nat.count_eq_card_filter_range]
      refine (Nat.count_mono_left fun n _ h => ?_).trans ((Nat.count_modEq_card (r := 2 ^ 32) (N two q) (by decide) c).le.trans (by split_ifs <;> omega))
      exact h.trans (Nat.mod_eq_of_lt hc).symm
    · rw [filter_false_of_mem fun n _ h => hc (by rw [← h]; exact Nat.mod_lt n (by decide)), card_empty]; exact Nat.zero_le _
  have h3 : lim B two ≤ 704 := by unfold lim; split <;> omega
  rw [sum_range_succ, sum_range_one] at h2
  have h4 := Nat.mul_le_mul_right (N two 0 / 2 ^ 32 + 1) h3
  have h5 := Nat.mul_le_mul_right (N two 1 / 2 ^ 32 + 1) h3
  have h6 := h1 0 (by decide)
  have h7 := h1 1 (by decide)
  intro q hq
  interval_cases q <;> omega
end Lachesis.MegaMoe.Gate
#print axioms Lachesis.MegaMoe.Gate.open_
#print axioms Lachesis.MegaMoe.Gate.small
