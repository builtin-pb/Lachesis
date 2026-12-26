import Kernels.MegaMoeEightGpus.ArithTicket
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Some gate is open

74 schedulers, 37 at home on each of two sides, draw tickets from four counters: on each side 12 first products and 14 second ones for each of the experts' `B` blocks of rows. Whoever holds a second ticket of block `b` waits at a gate (3089, 3092) until both first counters have passed `12 * b + 12`. No kernel is spoken of here: a scheduler is the list of the tickets that it was given, in the order in which its text asks for them. The shared expert's two pairs of counters are drawn from in the same way, without gates (`Takes`). -/

namespace Lachesis.MegaMoeEightGpus.Arith
open Finset

/-- A ticket: of the second matrix or not, the side, the number. -/
abbrev Draw := Bool × Nat × Nat

/-- How many tickets a side has. -/
def lim (B : Nat) (two : Bool) : Nat := if two then 14 * B else 12 * B

/-- The number of the warm-up's rounds (2760–2774), in which only first products are given out. -/
def warm (B : Nat) : Nat := if 4 ≤ B ∧ B ≤ 12 then max 2 (min ((24 * B + 73) / 74 - 1) 3) else min 2 ((24 * B + 73) / 74)

/-- One turn at one matrix: the tickets drawn, and the one that is good. It asks at home, and at the other side if the first answer is too large and there are 148 tickets or more. -/
inductive Turn (B h : Nat) (two : Bool) : List Draw → Option Nat → Prop
  | home {a} : a < lim B two → Turn B h two [(two, h, a)] (some a)
  | away {a b} : lim B two ≤ a → 148 ≤ 2 * lim B two → b < lim B two → Turn B h two [(two, h, a), (two, 1 - h, b)] (some b)
  | none {a} : lim B two ≤ a → 2 * lim B two < 148 → Turn B h two [(two, h, a)] none
  | both {a b} : lim B two ≤ a → 148 ≤ 2 * lim B two → lim B two ≤ b → Turn B h two [(two, h, a), (two, 1 - h, b)] none

/-- **What a scheduler at home on side `h` has drawn when it begins a round**: `some n` with `n` first products to take before its next second one, `none` when the first ones have run out. -/
inductive Did (B h : Nat) : Option Nat → List Draw → Prop
  | start : Did B h (some (warm B)) []
  | first {n l d a} : Did B h (some (n + 1)) l → Turn B h false d (some a) → Did B h (some n) (l ++ d)
  | out {n l d} : Did B h (some (n + 1)) l → Turn B h false d none → Did B h none (l ++ d)
  | second {l d a} : Did B h (some 0) l → Turn B h true d (some a) → Did B h (some 1) (l ++ d)
  | seconds {l d a} : Did B h none l → Turn B h true d (some a) → Did B h none (l ++ d)

/-- **A scheduler at rest** has drawn at the second matrix: it stands at the gate of block `c / 14` with ticket `c`, or has left the loop. -/
def Rest (B h : Nat) (l : List Draw) (g : Option Nat) : Prop := ∃ φ l' d, (φ = some 0 ∨ φ = none) ∧ Did B h φ l' ∧ Turn B h true d g ∧ l = l' ++ d

/-- What a scheduler draws from one of the shared expert's pairs of counters (1131, 3126): good tickets, until (`false`) there is none. -/
inductive Takes (B h : Nat) (two : Bool) : Bool → List Draw → Prop
  | start : Takes B h two true []
  | more {l d g} : Takes B h two true l → Turn B h two d g → Takes B h two g.isSome (l ++ d)

/-- The first `m` tickets of one counter. -/
def part (two : Bool) (q m : Nat) : Finset Draw := {two} ×ˢ {q} ×ˢ range m
theorem mem_part {two : Bool} {q m : Nat} {x : Draw} : x ∈ part two q m ↔ x.1 = two ∧ x.2.1 = q ∧ x.2.2 < m := by simp only [part, mem_product, mem_singleton, mem_range]
/-- How many tickets of a set are in a list. -/
def got (X : Finset Draw) (l : List Draw) : Nat := l.countP (· ∈ X)
theorem got_append (X : Finset Draw) (l d : List Draw) : got X (l ++ d) = got X l + got X d := List.countP_append ..
theorem got_sum (X : Finset Draw) : ∀ l, got X l = ∑ x ∈ X, l.count x
  | [] => by simp [got]
  | y :: l => by
    have h := got_sum X l
    unfold got at *
    simp only [List.countP_cons, List.count_cons, sum_add_distrib, h, decide_eq_true_eq, beq_iff_eq, sum_ite_eq]
/-- Of the first `m` tickets of either side, how many are in a list. -/
def sides (two : Bool) (m : Nat) (l : List Draw) : Nat := got (part two 0 m) l + got (part two 1 m) l
theorem sides_append (two : Bool) (m : Nat) (l d : List Draw) : sides two m (l ++ d) = sides two m l + sides two m d := by simp only [sides, got_append]; omega

variable {B h : Nat} {l d : List Draw} {g : Option Nat} {two : Bool}

theorem Turn.good (T : Turn B h two d g) {m : Nat} (hm : m ≤ lim B two) (hg : ∀ c, g = some c → m ≤ c) : sides two m d = 0 := by
  cases T <;> simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true] at hg <;> simp [sides, got, mem_part] <;> omega
theorem Turn.one (T : Turn B h two d g) (hh : h < 2) : sides two (lim B two) d = g.toList.length := by
  interval_cases h <;> cases T <;> simp [sides, got, mem_part, List.countP_cons] <;> (try split_ifs) <;> omega
theorem Turn.other (T : Turn B h two d g) {m : Nat} : sides (!two) m d = 0 := by
  cases T <;> simp [sides, got, mem_part]

/-- The first products are found to have run out. -/
def Gone (B h : Nat) (l : List Draw) : Prop := (∃ a, 12 * B ≤ a ∧ (false, h, a) ∈ l) ∧ (148 ≤ 24 * B → ∃ a, 12 * B ≤ a ∧ (false, 1 - h, a) ∈ l)

/-- **A scheduler that has always found a first product has one for each second and the warm-up's.** -/
theorem Did.count {φ : Option Nat} (D : Did B h φ l) (hh : h < 2) : match φ with
    | some n => sides false (12 * B) l + n = warm B + sides true (14 * B) l
    | none => Gone B h l := by
  induction D with
  | start => simp [sides, got]
  | first _ T ih =>
    have h1 := T.one hh; have h2 := T.other (m := 14 * B)
    simp only [lim, Bool.false_eq_true, ite_false, Bool.not_false, Option.toList_some, List.length_singleton] at h1 h2
    simp only [sides_append] at *; omega
  | second _ T ih =>
    have h1 := T.one hh; have h2 := T.other (m := 12 * B)
    simp only [lim, ite_true, Bool.not_true, Option.toList_some, List.length_singleton] at h1 h2
    simp only [sides_append] at *; omega
  | out _ T ih =>
    simp only [Gone, List.mem_append]
    cases T with
    | none h1 h2 => simp only [lim, Bool.false_eq_true, ite_false] at h1 h2; exact ⟨⟨_, h1, .inr (.head _)⟩, fun h => by omega⟩
    | both h1 _ h3 => simp only [lim, Bool.false_eq_true, ite_false] at h1 h3; exact ⟨⟨_, h1, .inr (.head _)⟩, fun _ => ⟨_, h3, .inr (.tail _ (.head _))⟩⟩
  | seconds _ _ ih =>
    obtain ⟨⟨a, h1, h2⟩, h3⟩ := ih
    exact ⟨⟨a, h1, List.mem_append_left _ h2⟩, fun h => (h3 h).imp fun _ h => ⟨h.1, List.mem_append_left _ h.2⟩⟩

theorem got_mono (q : Nat) {m m' : Nat} (h : m ≤ m') (l : List Draw) : got (part two q m) l ≤ got (part two q m') l := List.countP_mono_left fun x _ hx => by
  simp only [decide_eq_true_eq, mem_part] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩

/-- At rest it has as many for each second before the lowest gate waited for; and for every second but one. -/
theorem Rest.count (R : Rest B h l g) (hh : h < 2) {b : Nat} (hb : b ≤ B) (hg : ∀ c, g = some c → 14 * b ≤ c) :
    warm B + sides true (14 * b) l ≤ sides false (12 * B) l ∧ warm B + sides true (14 * B) l ≤ sides false (12 * B) l + 1 ∨ Gone B h l := by
  obtain ⟨φ, l', d, hφ, D, T, rfl⟩ := R
  have h0 := D.count hh
  rcases hφ with rfl | rfl
  · left
    have h1 := T.good (m := 14 * b) (by simp only [lim, ite_true]; omega) hg
    have h2 := T.other (m := 12 * B)
    have h4 := T.one hh
    have h5 : g.toList.length ≤ 1 := by cases g <;> simp
    simp only [Bool.not_true, lim, ite_true] at h2 h4
    have h3 : sides true (14 * b) l' ≤ sides true (14 * B) l' := Nat.add_le_add (got_mono _ (by omega) _) (got_mono _ (by omega) _)
    simp only [sides_append] at *; omega
  · right
    obtain ⟨⟨a, h1, h2⟩, h3⟩ := h0
    exact ⟨⟨a, h1, List.mem_append_left _ h2⟩, fun h => (h3 h).imp fun _ h => ⟨h.1, List.mem_append_left _ h.2⟩⟩

/-- Its home's second counter has passed the lowest gate waited for. -/
theorem Rest.last (R : Rest B h l g) {b : Nat} (hb : b ≤ B) (hg : ∀ c, g = some c → 14 * b ≤ c) : ∃ a, 14 * b ≤ a ∧ (true, h, a) ∈ l := by
  obtain ⟨φ, l', d, -, -, T, rfl⟩ := R
  have key : ∀ {a}, (true, h, a) ∈ d → 14 * b ≤ a → ∃ a, 14 * b ≤ a ∧ (true, h, a) ∈ l' ++ d := fun h1 h2 => ⟨_, h2, List.mem_append_right _ h1⟩
  cases T with
  | home _ => exact key (.head _) (hg _ rfl)
  | away h1 | none h1 | both h1 => simp only [lim, ite_true] at h1; exact key (.head _) (by omega)

/-- **It asks at the other side only when its home has run out.** -/
theorem Turn.stays (T : Turn B h two d g) : ∀ x ∈ d, x.2.1 = h ∨ ∃ a, lim B x.1 ≤ a ∧ (x.1, h, a) ∈ d := by
  cases T <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  case home | none => rw [hx]; exact .inl rfl
  all_goals
    rename_i h1 _ _
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, h1, .head _⟩
theorem Did.stays {φ : Option Nat} (D : Did B h φ l) : ∀ x ∈ l, x.2.1 = h ∨ ∃ a, lim B x.1 ≤ a ∧ (x.1, h, a) ∈ l := by
  induction D with
  | start => simp
  | _ =>
    rename_i T ih
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (ih x hx).imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1, List.mem_append_left _ h2⟩
    · exact (T.stays x hx).imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1, List.mem_append_right _ h2⟩
theorem Rest.stays (R : Rest B h l g) : ∀ x ∈ l, x.2.1 = h ∨ ∃ a, lim B x.1 ≤ a ∧ (x.1, h, a) ∈ l := by
  obtain ⟨φ, l', d, -, D, T, rfl⟩ := R
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (D.stays x hx).imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1, List.mem_append_left _ h2⟩
  · exact (T.stays x hx).imp_right fun ⟨a, h1, h2⟩ => ⟨a, h1, List.mem_append_right _ h2⟩

/-- **A gate is open.** Every scheduler is at rest, each counter has given 0, 1, 2, ... once each (`N` of them), and `c` is a ticket held of the lowest block that anybody waits for: both first counters have passed its gate. -/
theorem open_ {T : Fin 74 → List Draw} {G : Fin 74 → Option Nat} (R : ∀ s, Rest B (s.val % 2) (T s) (G s)) {N : Bool → Nat → Nat}
    (once : ∀ two, ∀ q < 2, ∀ c, ∑ s, (T s).count (two, q, c) = if c < N two q then 1 else 0)
    {s : Fin 74} {c : Nat} (hs : G s = some c) (least : ∀ s' c', G s' = some c' → c / 14 ≤ c' / 14) : ∀ q < 2, 12 * (c / 14) + 12 ≤ N false q := by
  intro q hq
  by_contra hN
  have two2 : ∀ s : Fin 74, s.val % 2 < 2 := fun s => Nat.mod_lt _ (by decide)
  have hc : c < 14 * B := by
    obtain ⟨_, _, _, -, -, h, -⟩ := R s
    rw [hs] at h; cases h <;> assumption
  generalize hb : c / 14 = b at *
  have hbB : b < B := by omega
  have hl : ∀ s' c', G s' = some c' → 14 * b ≤ c' := fun s' c' h => by have := least s' c' h; omega
  -- a ticket drawn is one of the counter's
  have below : ∀ {s x}, x ∈ T s → x.2.1 < 2 → x.2.2 < N x.1 x.2.1 := fun {s x} hx h2 => by
    by_contra h
    have h1 := once x.1 _ h2 x.2.2
    rw [ite_eq_right h, sum_eq_zero_iff] at h1
    exact List.count_eq_zero.1 (h1 s (mem_univ _)) hx
  -- how many of a counter's first `m` are drawn
  have all : ∀ two, ∀ p < 2, ∀ m, ∑ s, got (part two p m) (T s) = min m (N two p) := fun two p hp m => by
    simp only [got_sum]
    rw [sum_comm, part, sum_product, sum_singleton, sum_product, sum_singleton, sum_congr rfl fun c _ => once two p hp c, ← card_filter]
    rw [show (range m).filter (fun c => c < N two p) = range (min m (N two p)) by ext; simp only [mem_filter, mem_range]; omega, card_range]
  -- who is at home where a counter has not run out draws there alone
  have home : ∀ two, ∀ p < 2, N two p < lim B two → ∀ s : Fin 74, s.val % 2 = p → ∀ m, got (part two (1 - p) m) (T s) = 0 := fun two p hp hlt s hsp m => by
    unfold got
    rw [List.countP_eq_zero]
    intro x hx hm
    simp only [decide_eq_true_eq, mem_part] at hm
    rcases (R s).stays x hx with h | ⟨a, h1, h2⟩
    · omega
    · have := below h2 (two2 s); rw [hm.1, hsp] at this; rw [hm.1] at h1; simp only at this; omega
  have hfq : N false q < lim B false := by simp only [lim, Bool.false_eq_true, ite_false]; omega
  -- at home at `q` nobody has seen the first products run out
  have stay : ∀ s : Fin 74, s.val % 2 = q → warm B + sides true (14 * b) (T s) ≤ got (part false q (12 * B)) (T s) := fun s hsq => by
    have h1 := (((R s).count (two2 s) hbB.le (hl s)).resolve_right fun ⟨⟨a, a1, a2⟩, _⟩ => by
      have := below a2 (two2 s); simp only [hsq] at this; omega).1
    have h2 := home false q hq hfq s hsq (12 * B)
    refine h1.trans ?_
    unfold sides
    interval_cases q <;> simp_all
  have h37 : ∑ s : Fin 74, (if s.val % 2 = q then warm B else 0) = 37 * warm B := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    congr 1
    interval_cases q <;> decide
  have hF := all false q hq (12 * B)
  by_cases h6 : B ≤ 6
  · -- few blocks: the warm-up alone is too much for side `q`
    have h1 : ∑ s : Fin 74, (if s.val % 2 = q then warm B else 0) ≤ ∑ s, got (part false q (12 * B)) (T s) := sum_le_sum fun s _ => by
      split_ifs with h
      · have := stay s h; omega
      · exact Nat.zero_le _
    rw [h37, hF] at h1
    have h2 : 37 * warm B ≤ 12 * b + 11 := by omega
    unfold warm at h2; split_ifs at h2 <;> omega
  have hw : 2 ≤ warm B := by unfold warm; split_ifs <;> omega
  -- the second counters have passed `b`
  have h3 : ∀ p < 2, 14 * b ≤ N true p := fun p hp => by
    have h0 : (⟨p, by omega⟩ : Fin 74).val % 2 = p := Nat.mod_eq_of_lt hp
    obtain ⟨a, a1, a2⟩ := (R ⟨p, by omega⟩).last hbB.le (hl _)
    rw [h0] at a2
    have := below a2 hp
    simp only at this; omega
  by_cases ho : N true (1 - q) < 14 * B
  · -- the other side has second products left: those of side `q` were all given to its own
    have h1 : ∑ s : Fin 74, ((if s.val % 2 = q then warm B else 0) + got (part true q (14 * b)) (T s)) ≤ ∑ s, got (part false q (12 * B)) (T s) := sum_le_sum fun s _ => by
      split_ifs with h
      · have h1 := stay s h
        have h2 : got (part true q (14 * b)) (T s) ≤ sides true (14 * b) (T s) := by unfold sides; interval_cases q <;> omega
        omega
      · have h2 := home true (1 - q) (by omega) (by simpa [lim] using ho) s (by have := two2 s; omega) (14 * b)
        rw [show 1 - (1 - q) = q by omega] at h2; omega
    rw [sum_add_distrib, h37, hF, all true q hq] at h1
    have := h3 q hq; omega
  · -- it has none left: too many second products are given out for the first ones that there are
    have h1 : ∑ s : Fin 74, (1 + sides true (14 * B) (T s)) ≤ ∑ s, sides false (12 * B) (T s) := sum_le_sum fun s _ => by
      have := (((R s).count (two2 s) hbB.le (hl s)).resolve_right fun ⟨⟨a, a1, a2⟩, a3⟩ => by
        obtain ⟨a', a4, a5⟩ := a3 (by omega)
        have b1 := below a2 (two2 s)
        have b2 := below a5 (show 1 - s.val % 2 < 2 by omega)
        simp only at b1 b2
        rcases (show q = s.val % 2 ∨ q = 1 - s.val % 2 by have := two2 s; omega) with h | h
        · rw [← h] at b1; omega
        · rw [← h] at b2; omega).2
      omega
    simp only [sides, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [all true 0 (by decide), all true 1 (by decide), all false 0 (by decide), all false 1 (by decide)] at h1
    have h4 := h3 0 (by decide); have h5 := h3 1 (by decide)
    interval_cases q <;> simp only [Nat.sub_zero, Nat.sub_self] at ho <;> omega

/-! ## No counter comes round -/

/-- How often a list draws from one counter. -/
def from_ (two : Bool) (q : Nat) (l : List Draw) : Nat := l.countP fun x => x.1 = two ∧ x.2.1 = q
theorem from_append (q : Nat) (l d : List Draw) : from_ two q (l ++ d) = from_ two q l + from_ two q d := List.countP_append ..
theorem Turn.spent {kd : Bool} (T : Turn B h kd d g) (hh : h < 2) (q : Nat) : from_ two q d ≤ sides two (lim B two) d + if kd = two ∧ g = Option.none then 1 else 0 := by
  by_cases h0 : kd = two
  · subst h0
    rw [T.one hh]
    have h1 : from_ kd q d ≤ 1 := by
      have : h ≠ 1 - h := by omega
      cases T <;> simp only [from_, List.countP_cons, List.countP_nil, true_and, decide_eq_true_eq] <;> split_ifs <;> omega
    cases g <;> simpa using h1
  · have h1 : from_ two q d = 0 := by cases T <;> simp [from_, h0]
    omega
theorem Did.spent {φ : Option Nat} (D : Did B h φ l) (hh : h < 2) (q : Nat) : from_ two q l ≤ sides two (lim B two) l + if two = false ∧ φ = none then 1 else 0 := by
  induction D with
  | start => simp [from_]
  | out _ T ih => have := T.spent hh (two := two) q; rw [from_append, sides_append]; cases two <;> simp_all <;> omega
  | _ => rename_i T ih; have := T.spent hh (two := two) q; rw [from_append, sides_append]; simp only [reduceCtorEq, and_false, ite_false] at *; omega
/-- **A scheduler draws at most once from a counter for nothing.** -/
theorem Rest.spent (R : Rest B h l g) (hh : h < 2) (two : Bool) (q : Nat) : from_ two q l ≤ sides two (lim B two) l + 1 := by
  obtain ⟨φ, l', d, -, D, T, rfl⟩ := R
  have h1 := D.spent hh (two := two) q
  have h2 := T.spent hh (two := two) q
  rw [from_append, sides_append]
  split_ifs at h1 h2 with h3 h4 h4 <;> first | omega | (rw [h3.1] at h4; cases h4.1)
theorem Takes.spent {on : Bool} (D : Takes B h two on l) (hh : h < 2) (q : Nat) : from_ two q l ≤ sides two (lim B two) l + if on then 0 else 1 := by
  induction D with
  | start => simp [from_]
  | more _ T ih =>
    have := T.spent hh (two := two) q
    rw [from_append, sides_append]
    rename_i g _
    cases g <;> simp at * <;> omega
/-- **Who has left has seen its home's counter run out**, so all tickets of a side are given when one of its own has left. -/
theorem Takes.done (D : Takes B h two false l) : ∃ a, lim B two ≤ a ∧ (two, h, a) ∈ l := by
  generalize ho : false = on at D
  cases D with
  | start => cases ho
  | more _ T =>
    rename_i g _
    cases T with
    | home | away => cases ho
    | none h1 | both h1 => exact ⟨_, h1, List.mem_append_right _ (.head _)⟩

/-- **No counter comes round**: where the answers begin again from 0 after 2 ^ 32, fewer than that are drawn; for the experts' counters by `Rest.spent`, for the shared one's by `Takes.spent`. -/
theorem small {T : Fin 74 → List Draw} (hB : B ≤ 559) (spent : ∀ s, ∀ q < 2, from_ two q (T s) ≤ sides two (lim B two) (T s) + 1) {N : Nat → Nat}
    (once : ∀ q < 2, ∀ c, ∑ s, (T s).count (two, q, c) = ((range (N q)).filter fun n => n % 2 ^ 32 = c).card)
    (all : ∀ q < 2, N q = ∑ s, from_ two q (T s)) : ∀ q < 2, N q < 2 ^ 32 := by
  have h1 : ∀ q < 2, N q ≤ ∑ s, sides two (lim B two) (T s) + 74 := fun q hq => by
    rw [all q hq]
    refine (sum_le_sum fun s _ => spent s q hq).trans ?_
    rw [sum_add_distrib]; simp
  have h2 : ∀ q < 2, ∑ s, got (part two q (lim B two)) (T s) ≤ lim B two * (N q / 2 ^ 32 + 1) := fun q hq => by
    simp only [got_sum]
    rw [sum_comm, part, sum_product, sum_singleton, sum_product, sum_singleton]
    have h0 : ∑ _c ∈ range (lim B two), (N q / 2 ^ 32 + 1) = lim B two * (N q / 2 ^ 32 + 1) := by rw [sum_const, card_range, smul_eq_mul]
    rw [← h0]
    refine sum_le_sum fun c _ => ?_
    rw [once q hq]
    by_cases hc : c < 2 ^ 32
    · rw [← Nat.count_eq_card_filter_range]
      refine (Nat.count_mono_left fun n _ h => ?_).trans ((Nat.count_modEq_card (r := 2 ^ 32) (N q) (by decide) c).le.trans (by split_ifs <;> omega))
      exact h.trans (Nat.mod_eq_of_lt hc).symm
    · rw [filter_false_of_mem fun n _ h => hc (by rw [← h]; exact Nat.mod_lt n (by decide)), card_empty]; exact Nat.zero_le _
  have h3 : lim B two ≤ 7826 := by unfold lim; split <;> omega
  simp only [sides, sum_add_distrib] at h1
  have h4 := (h2 0 (by decide)).trans (Nat.mul_le_mul_right _ h3)
  have h5 := (h2 1 (by decide)).trans (Nat.mul_le_mul_right _ h3)
  have h6 := h1 0 (by decide)
  have h7 := h1 1 (by decide)
  intro q hq
  interval_cases q <;> omega
end Lachesis.MegaMoeEightGpus.Arith
