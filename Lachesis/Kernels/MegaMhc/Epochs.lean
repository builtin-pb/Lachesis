import Kernels.MegaMhc.Passes

/-! # Which phase a slot is in

The slots of the shared array and of the Tensor Memory go round between their users: each word of the block's rings opens a slot to its next user, and a slot's epoch is the number of the phase. `epochs` says for each turn of a role's loop how many phases of which words the thread has waited for at an offset (`hop`), or how often it has arrived there: `v` in the first 24 turns, and `R` more in each 24 after. `Ways.epoch` is that this is so. -/

namespace Lachesis.MegaMhc
open Front Flow

structure Epoch where
  y : Nat
  o : Nat
  hop : Bool
  v : Nat
  R : Nat
  deriving DecidableEq, Repr

/-- The words, by the slots they are for: free and full for the residual and x of hidden block `k`, and done with by Post; for the weights of `k % 2`, the four slots of A, the two of D and of the coefficients, and the rows' sums. -/
abbrev resE (k : Nat) := 227360 + 8 * k
abbrev resF (k : Nat) := 227328 + 8 * k
abbrev resR (k : Nat) := 227392 + 8 * k
abbrev fnE (b : Nat) := 227440 + 8 * b
abbrev fnF (b : Nat) := 227424 + 8 * b
abbrev aE (h : Nat) := 227488 + 8 * h
abbrev aF (h : Nat) := 227456 + 8 * h
abbrev dE (q : Nat) := 227536 + 8 * q
abbrev dF (q : Nat) := 227520 + 8 * q
abbrev cE (z : Nat) := 227568 + 8 * z
abbrev cF (z : Nat) := 227552 + 8 * z
abbrev sumE := 227592
abbrev sumF := 227584

def epochs (w : Nat) (el h last : Bool) (c : Nat) : List Epoch :=
  let s := c / 6
  let k := c % 6 - 1
  if w = 0 then (List.range 4).flatMap fun k => [⟨resE k, 18 + 30 * k, true, c, 24⟩, ⟨resF k, 31 + 30 * k, false, c, 24⟩]
  else if w = 1 then (List.range 4).flatMap fun k => [⟨fnE (k % 2), 14 + 29 * k, true, 2 * c + k / 2, 48⟩, ⟨fnF (k % 2), 18 + 29 * k, true, 2 * c + k / 2, 48⟩, ⟨fnF (k % 2), 30 + 29 * k, false, 2 * c + k / 2, 48⟩]
  else if w = 2 then
    if !el || c % 6 = 0 || c % 6 = 5 then [] else
      [⟨fnF (k % 2), 8, true, 2 * s + k / 2 + 1, 8⟩, ⟨fnE (k % 2), 756, false, 2 * s + k / 2, 8⟩, ⟨dE (s % 2), 8, true, s / 2, 2⟩, ⟨dF (s % 2), 756, false, s / 2, 2⟩] ++
        (List.range 8).flatMap fun r => [⟨aF (r % 4), [13, 105, 197, 289, 381, 473, 566, 659].getD r 0, true, 8 * s + 2 * k + r / 4 + 1, 32⟩, ⟨aE (r % 4), [99, 191, 283, 375, 467, 560, 653, 746].getD r 0, false, 8 * s + 2 * k + r / 4, 32⟩]
  else if w = 3 then
    if el then ((List.range 4).flatMap fun k => [⟨resR k, 30 + 60 * k, true, c + 1, 24⟩, ⟨resE k, if k < 3 then 68 + 60 * k else if last then 248 else 280, false, c, 24⟩]) ++
      ⟨sumF, if last then 260 else 292, true, c + 1, 24⟩ :: ⟨sumE, if last then 298 else 330, false, c, 24⟩ ::
        if last then [] else [⟨cE ((c + 1) % 2), 225, true, (c + 1) / 2, 12⟩, ⟨cF ((c + 1) % 2), 271, false, (c + 1) / 2, 12⟩]
    else [⟨sumF, if last then 152 else 165, true, c + 1, 24⟩]
  else if w < 12 then
    let g := w / 4 - 1
    if c % 6 = 0 then ⟨cF (s % 2), 6, true, s / 2 + 1, 2⟩ :: if el then [⟨cE (s % 2), 43, false, s / 2, 2⟩] else []
    else if c % 6 = 5 then ⟨sumE, 7, true, s, 4⟩ :: if el then [⟨sumF, if h then 39 else 50, false, s, 4⟩] else []
    else ⟨resF k, 10, true, s + 1, 4⟩ :: ((List.range 4).flatMap fun r => [⟨aE (g + 2 * (r % 2)), (if g = 0 then [57, 240, 418, 593] else [58, 242, 420, 595]).getD r 0, true, 8 * s + 2 * k + r / 2, 32⟩,
        ⟨aF (g + 2 * (r % 2)), (if g = 0 then [202, 380, 556, 733] else [204, 382, 558, 735]).getD r 0, false, 8 * s + 2 * k + r / 2, 32⟩]) ++ if el then [⟨resR k, 749 + 2 * g, false, s, 4⟩] else []
  else [⟨dF (c % 2), 21, true, c / 2 + 1, 12⟩, ⟨sumF, if el then 71 else 69, true, c + 1, 24⟩] ++
    if el then [⟨dE (c % 2), 65, false, c / 2, 12⟩, ⟨sumE, (if w = 12 then 95 else 91) + if h then 0 else 15, false, c, 24⟩] else []

def Epoch.says (r : Epoch) (s : Cnt) (n : Nat) : Bool := Nat.beq (bif r.hop then s.h else s.a) (r.v + r.R * n)
/-- The entries of word `x` in turn `c` are so, where the thread stands at `s` there as the turn begins. -/
def fair (w : Nat) (el h last : Bool) (c x n : Nat) (s : Cnt) : Bool := let t := turnTag w el h last c
  (epochs w el h last c).all fun r => !Nat.beq r.y x || r.says (s.run x (upto t.marks r.o)) n
def tallies (w : Nat) (el h : Bool) (x n : Nat) : Nat → Nat → Cnt → Option Cnt
  | 0, _, s => some s
  | m + 1, c, s => bif fair w el h false c x n s && fair w el h true c x n s then tallies w el h x n m (c + 1) (s.run x (turnTag w el h false c).marks) else none
/-- Each round of 24 turns adds `R` to what an entry of the word tells. -/
def grown (w : Nat) (el h : Bool) (x : Nat) (s s' : Cnt) : Bool := s.like s' && (List.range 24).all fun c => [false, true].all fun last => (epochs w el h last c).all fun r => !Nat.beq r.y x || Nat.beq (bif r.hop then s'.h else s'.a) ((bif r.hop then s.h else s.a) + r.R)
def tallied (w : Nat) (el h : Bool) (x : Nat) : Bool := match tallies w el h x 0 24 0 (begins w el x) with
  | none => false
  | some s => match tallies w el h x 1 24 0 s with
    | none => false
    | some s' => grown w el h x s s'
/-- The words that its entries name. -/
def told_of (w : Nat) (el h : Bool) : List Nat := words.filter fun x => (List.range 24).any fun c => (epochs w el h false c).any (Nat.beq ·.y x)

noncomputable def warpTold (w : Nat) : Bool := [true, false].all fun el => [true, false].all fun h => let l := told_of w el h; (List.range 24).all fun c => [true, false].all fun last => (epochs w el h last c).all fun r => l.contains r.y && Nat.ble r.o (turnTag w el h last c).log.len && (r.hop || !turning w el || holds r.y w el)
def warpFair (w : Nat) (el : Bool) : Bool := [true, false].all fun h => !turning w el || (told_of w el h).all (tallied w el h)
set_option maxRecDepth 100000
private theorem told_ok : ((List.range 16).all warpTold) = true := by decide +kernel
/-- Warps of one group of Post, and the draining warps past the first, do the same. -/
def rep (w : Nat) : Nat := if w < 4 then w else if w < 12 then w / 4 * 4 else min w 13
private theorem rep_tag : ∀ {w}, w < 16 → turnTag (rep w) = turnTag w ∧ epochs (rep w) = epochs w ∧ begins (rep w) = begins w ∧ turning (rep w) = turning w ∧ rep w ∈ [0, 1, 2, 3, 4, 8, 12, 13] := by
  intro w hw
  interval_cases w <;> exact ⟨rfl, rfl, rfl, rfl, by decide⟩
theorem rep_stand {w : Nat} (hw : w < 16) (el h : Bool) (x : Nat) : ∀ i, stand (rep w) el h x i = stand w el h x i
  | 0 => by rw [stand, (rep_tag hw).2.2.1]; rfl
  | i + 1 => by rw [stand, rep_stand hw el h x i, (rep_tag hw).1]; rfl
private theorem f0 : (warpFair 0 true && warpFair 0 false) = true := by decide +kernel
private theorem f1 : (warpFair 1 true && warpFair 1 false) = true := by decide +kernel
private theorem f2 : (warpFair 2 true && warpFair 2 false) = true := by decide +kernel
private theorem f3 : (warpFair 3 true && warpFair 3 false) = true := by decide +kernel
private theorem f4 : (warpFair 4 true && warpFair 4 false) = true := by decide +kernel
private theorem f8 : (warpFair 8 true && warpFair 8 false) = true := by decide +kernel
private theorem f12 : (warpFair 12 true && warpFair 12 false) = true := by decide +kernel
private theorem f13 : (warpFair 13 true && warpFair 13 false) = true := by decide +kernel
private theorem fair_ok {w : Nat} (hw : w ∈ [0, 1, 2, 3, 4, 8, 12, 13]) (el : Bool) : warpFair w el = true := by
  have : (warpFair w true && warpFair w false) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [f0, f1, f2, f3, f4, f8, f12, f13]
  rw [Bool.and_eq_true] at this
  cases el <;> [exact this.2; exact this.1]

section
variable {w : Nat} {el h : Bool} {x : Nat}
theorem tallies_says : ∀ {m c n : Nat} {s s' : Cnt}, tallies w el h x n m c s = some s' → (∀ k < m, ∀ last, fair w el h last (c + k) x n (on w el h x s c k) = true) ∧ s' = on w el h x s c m
  | 0, _, _, _, _, h => by cases h; exact ⟨nofun, rfl⟩
  | m + 1, c, n, s, s', hh => by
    unfold tallies at hh
    rw [Bool.cond_eq_ite] at hh
    split at hh <;> rename_i hb
    · obtain ⟨h1, h2⟩ := tallies_says hh
      rw [Bool.and_eq_true] at hb
      refine ⟨fun k hk last => ?_, by rw [on_succ]; exact h2⟩
      cases k with
      | zero => cases last <;> [exact hb.1; exact hb.2]
      | succ k => rw [on_succ, show c + (k + 1) = c + 1 + k by omega]; exact h1 k (by omega) last
    · cases hh

/-- **In every turn an entry is so.** -/
theorem tallied_says (H : tallied w el h x = true) (i : Nat) (last : Bool) {r : Epoch} (hr : r ∈ epochs w el h last (i % 24)) (hx : r.y = x) :
    (bif r.hop then ((stand w el h x i).run x (upto (turnTag w el h last (i % 24)).marks r.o)).h else ((stand w el h x i).run x (upto (turnTag w el h last (i % 24)).marks r.o)).a) = r.v + r.R * (i / 24) := by
  unfold tallied at H
  split at H
  · cases H
  rename_i s h1
  split at H
  · cases H
  rename_i s' h2
  obtain ⟨f1, e1⟩ := tallies_says h1
  obtain ⟨f2, e2⟩ := tallies_says h2
  unfold grown at H
  rw [Bool.and_eq_true] at H
  obtain ⟨A, B, hB, e3⟩ := Cnt.like_more H.1
  have hl : i % 24 < 24 := Nat.mod_lt _ (by decide)
  have hg := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 H.2 _ (List.mem_range.2 hl)) last (by cases last <;> simp)) r hr
  rw [hx, Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq, e3] at hg
  have e0 : stand w el h x 24 = s := (stand_on 0 24 le_rfl).trans e1.symm
  have key : ∀ q, ∃ P Q, Q % 2 = 0 ∧ stand w el h x (24 * (q + 1)) = s.more P Q ∧ P = q * A ∧ Q = q * B := by
    intro q
    induction q with
    | zero => exact ⟨0, 0, rfl, e0, by simp, by simp⟩
    | succ q ih =>
      obtain ⟨P, Q, q1, q2, q3, q4⟩ := ih
      refine ⟨A + P, B + Q, by omega, ?_, by rw [q3]; ring, by rw [q4]; ring⟩
      rw [show 24 * (q + 1 + 1) = 24 * (q + 1) + 24 by omega, stand_on _ _ le_rfl, q2, on_more q1, ← e2, e3, Cnt.more_more]
  have use : ∀ {n : Nat} {t : Cnt}, fair w el h last (i % 24) x n t = true → (bif r.hop then (t.run x (upto (turnTag w el h last (i % 24)).marks r.o)).h else (t.run x (upto (turnTag w el h last (i % 24)).marks r.o)).a) = r.v + r.R * n := fun hf => by
    have := List.all_eq_true.1 hf r hr
    rw [hx, Nat.beq_refl, Bool.not_true, Bool.false_or] at this
    exact Nat.eq_of_beq_eq_true this
  have hi : i = 24 * (i / 24) + i % 24 := by omega
  generalize i % 24 = c at *
  generalize i / 24 = q at *
  subst hi
  rw [stand_on q c hl.le]
  cases q with
  | zero => have := f1 c hl last; rw [Nat.zero_add] at this; exact use this
  | succ q =>
    obtain ⟨P, Q, q1, q2, q3, q4⟩ := key q
    rw [q2, on_more q1, Cnt.run_more q1]
    have := f2 c hl last
    rw [Nat.zero_add] at this
    have := use this
    cases hh : r.hop <;> rw [hh] at this hg <;> simp only [Bool.cond_true, Bool.cond_false, Cnt.more] at this hg ⊢
    · have e := Nat.add_left_cancel hg
      rw [q3, e]; linarith [Nat.mul_comm q r.R, Nat.mul_succ r.R q]
    · have e := Nat.add_left_cancel hg
      rw [q4, e]; linarith [Nat.mul_comm q r.R, Nat.mul_succ r.R q]
end

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- **What an entry tells is so**: before the step at its offset in the thread's turn `i` the thread has waited for so many phases of the word, or arrived there so often; and who arrives there holds the word. -/
theorem epoch {u : Threads S} {j i : Nat} {x : Tag × Spot} (hx : W.tag u j = some x) (hj : j + (W.who u).skip = 7 + i) (hi : i < (W.who u).turns) (h16 : (W.who u).w < 16) {r : Epoch} (hr : r ∈ epochs (W.who u).w (W.who u).el (W.who u).half (decide (i + 1 = (W.who u).turns)) (i % 24)) :
    r.y ∈ words ∧ r.o ≤ x.1.log.len ∧ (r.hop = false → holds r.y (W.who u).w (W.who u).el = true) ∧ (bif r.hop then W.hops u r.y (W.base u j + r.o) else W.arrs u r.y (W.base u j + r.o)) = r.v + r.R * (i / 24) := by
  have ht := Who.turning_of (W.fits u) (by omega) h16
  have hb : ∀ b : Bool, b ∈ [true, false] := by decide
  have h1 := List.all_eq_true.1 told_ok _ (List.mem_range.2 h16)
  obtain ⟨r1, r2, -, r4, r5⟩ := rep_tag h16
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 _ (hb (W.who u).el)) _ (hb (W.who u).half)) _ (List.mem_range.2 (Nat.mod_lt i (show 0 < 24 by decide)))) _ (hb (decide (i + 1 = (W.who u).turns)))) r hr
  simp only [Bool.and_eq_true, Nat.ble_eq, ht, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
  obtain ⟨⟨h4, h5⟩, h6⟩ := h1
  have h4 := List.contains_iff_mem.1 h4
  have hf := List.all_eq_true.1 (fair_ok r5 (W.who u).el) _ (hb (W.who u).half)
  rw [r4, ht, Bool.not_true, Bool.false_or] at hf
  have hT := List.all_eq_true.1 hf r.y (by unfold told_of at h4 ⊢; rw [r2]; exact h4)
  have e : x = (W.who u).turn i := by
    have h : (W.who u).sched (j + (W.who u).skip) = some x := hx
    rw [hj, Who.sched_turn hi] at h; exact (Option.some.inj h).symm
  have e : x.1 = turnTag (W.who u).w (W.who u).el (W.who u).half (decide (i + 1 = (W.who u).turns)) (i % 24) := by rw [e]; exact Who.turn_tag hi h16
  rw [← e] at h5
  refine ⟨List.mem_of_mem_filter h4, h5, fun h => h6.resolve_left (by simp [h]), ?_⟩
  unfold hops arrs
  rw [W.cnt_leg u _ hx h5, hj, Who.sched_loop hi h16, e]
  have := tallied_says hT i _ (r := r) (by rw [r2]; exact hr) rfl
  rwa [rep_stand h16, r1] at this
end Ways
end Lachesis.MegaMhc
