import Kernels.MegaMhc.Course

/-! # Who runs a leg, and when

`Who.At` turns `Who.sched` round: from the name of a leg it says which warps and lanes run it, at which index of their way, and with which numbers. -/

namespace Lachesis.MegaMhc
open Front Flow
namespace Who
variable (u : Who)

/-- The warps that Norm's tickets go to. -/
abbrev ticks : Prop := 4 ≤ u.w ∧ u.w < 12 ∨ 20 ≤ u.w
/-- The index of the `n`-th ticket's leg. -/
abbrev tickAt (n : Nat) : Nat := 7 + u.turns + (if u.w < 12 then 1 else 0) + (n + 1)

/-- What the name of the `j`-th leg says: `s` is a split of the block, `n` a token of the warp or a ticket. -/
def At (j : Nat) (x : Tag × Spot) : Prop := match x.1 with
  | .wait => j = 0 ∧ x.2 = u.start
  | .first w el => j = 1 ∧ w = min u.w 4 ∧ (u.w < 3 → el = u.el) ∧ x.2 = u.start
  | .mix on => j = 2 ∧ on = decide (u.head < u.tiles) ∧ x.2 = u.start
  | .mixR c => j = 3 ∧ c = u.shares u.mixes ∧ x.2 = u.start
  | .norm on => j = 4 ∧ on = decide (u.head < u.tiles) ∧ x.2 = u.start
  | .normR c => j = 5 ∧ c = u.shares u.norms ∧ x.2 = u.start
  | .go r v => j = 6 ∧ u.goes = .go r v ∧ x.2 = u.start
  | .res q last => u.w = 0 ∧ u.el = true ∧ ∃ s < u.splits, j = 7 + s ∧ q = s % 2 ∧ last = u.last s ∧ x.2 = u.split s
  | .fn last => u.w = 1 ∧ u.el = true ∧ ∃ s < u.splits, j = 7 + s ∧ last = u.last s ∧ x.2 = u.split s
  | .mulP q => u.w = 2 ∧ ∃ s < u.splits, j = 7 + 6 * s ∧ q = s % 4 ∧ x.2 = u.split s
  | .mulK el q k => u.w = 2 ∧ el = u.el ∧ k < 4 ∧ ∃ s < u.splits, j = 7 + 6 * s + 1 + k ∧ q = s % 2 ∧ x.2 = u.split s (s / 2 % 2)
  | .mulE el q last => u.w = 2 ∧ el = u.el ∧ ∃ s < u.splits, j = 7 + 6 * s + 5 ∧ q = s % 4 ∧ last = u.last s ∧ x.2 = u.split s (s / 2 % 2)
  | .coef el last q => u.w = 3 ∧ el = u.el ∧ ∃ s < u.splits, j = 7 + s ∧ q = s % 4 ∧ last = u.last s ∧ x.2 = u.split s
  | .drain w12 el q h last => 12 ≤ u.w ∧ u.w < 16 ∧ w12 = decide (u.w = 12) ∧ el = u.el ∧ h = decide (15 < u.l) ∧ ∃ s < u.splits, j = 7 + s ∧ q = s % 4 ∧ last = u.last s ∧ x.2 = u.split s
  | .postP g el q => 4 ≤ u.w ∧ u.w < 12 ∧ g = u.w / 4 - 1 ∧ el = u.el ∧ ∃ s < u.splits, j = 7 + 6 * s ∧ q = s % 4 ∧ x.2 = u.split s
  | .postK g el q k => 4 ≤ u.w ∧ u.w < 12 ∧ g = u.w / 4 - 1 ∧ el = u.el ∧ k < 4 ∧ ∃ s < u.splits, j = 7 + 6 * s + 1 + k ∧ q = s % 2 ∧ x.2 = u.split s (s / 2 % 2)
  | .postE g el q h last => 4 ≤ u.w ∧ u.w < 12 ∧ g = u.w / 4 - 1 ∧ el = u.el ∧ h = decide (u.l % 4 ≠ 0) ∧ ∃ s < u.splits, j = 7 + 6 * s + 5 ∧ q = s % 4 ∧ last = u.last s ∧ x.2 = u.split s (s / 2 % 2)
  | .tok c one => 16 ≤ u.w ∧ u.w < 20 ∧ c = u.lane ∧ one = decide (u.iters < 2) ∧ ∃ n < u.tokens, j = 7 + (u.iters + 1) * n ∧ x.2 = u.spell n 0
  | .pass last => 16 ≤ u.w ∧ u.w < 20 ∧ ∃ n < u.tokens, ∃ r, 0 < r ∧ r < u.iters ∧ last = decide (r + 1 = u.iters) ∧ j = 7 + (u.iters + 1) * n + r ∧ x.2 = u.spell n r
  | .tokE h last => 16 ≤ u.w ∧ u.w < 20 ∧ h = decide (23 < u.l) ∧ ∃ n < u.tokens, last = decide (n + 1 = u.tokens) ∧ j = 7 + (u.iters + 1) * n + u.iters ∧ x.2 = u.spell n u.iters
  | .tick p c => u.ticks ∧ ∃ n, j = u.tickAt n ∧ u.fine (n + 1) = true ∧ p = u.task (u.tk n) % 3 ∧ c = u.pair (u.tk n) ∧ x.2 = { u.done with tk := u.tk n }
  | .tickEnd first => u.ticks ∧ first = decide (u.l = 0) ∧ ∃ n, j = u.tickAt n ∧ u.fine n = true ∧ u.good (u.tk n) = false ∧ x.2 = { u.done with tk := u.tk n }
  | .postOut g => 4 ≤ u.w ∧ u.w < 12 ∧ g = u.w / 4 - 1 ∧ j = 7 + u.turns ∧ x.2 = u.done
  | .out3 => u.w = 3 ∧ j = 7 + u.turns ∧ x.2 = u.done
  | .out | .outN | .goN | .fin | .exit => 7 + u.turns ≤ j ∧ x.2 = u.done

variable {u}

theorem at_early {j : Nat} (hj : j < 7) : u.At j (u.early j, u.start) := by
  have hg : ∃ r v, u.goes = .go r v := by unfold goes; (repeat' split) <;> exact ⟨_, _, rfl⟩
  obtain ⟨r, v, hg⟩ := hg
  interval_cases j <;> simp [early, hg, At]
  intro h h'; omega

theorem at_turn {i : Nat} (hw : u.w < 24) (hi : i < u.turns) : u.At (7 + i) (u.turn i) := by
  unfold turns at hi
  unfold turn
  by_cases h0 : u.w = 0
  · rw [ite_eq_left (.inl h0)] at hi
    rw [ite_eq_left h0]
    split at hi
    · next he => exact ⟨h0, he, i, hi, rfl, rfl, rfl, rfl⟩
    · omega
  by_cases h1 : u.w = 1
  · rw [ite_eq_left (.inr h1)] at hi
    rw [ite_eq_right h0, ite_eq_left h1]
    split at hi
    · next he => exact ⟨h1, he, i, hi, rfl, rfl, rfl⟩
    · omega
  by_cases h2 : u.w = 2
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_left h2] at hi
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have hs : i / 6 < u.splits := by omega
    have hr : i % 6 < 6 := Nat.mod_lt _ (by omega)
    split
    · exact ⟨h2, _, hs, by omega, rfl, rfl⟩
    split
    · exact ⟨h2, rfl, _, hs, by omega, rfl, rfl, rfl⟩
    · exact ⟨h2, rfl, by omega, _, hs, by omega, rfl, rfl⟩
  by_cases h3 : u.w = 3
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_right h2, ite_eq_left h3] at hi
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    exact ⟨h3, rfl, _, hi, rfl, rfl, rfl, rfl⟩
  by_cases h4 : u.w < 12
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hi
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    have hs : i / 6 < u.splits := by omega
    have hr : i % 6 < 6 := Nat.mod_lt _ (by omega)
    have hw : 4 ≤ u.w := by omega
    split
    · exact ⟨hw, h4, rfl, rfl, _, hs, by omega, rfl, rfl⟩
    split
    · exact ⟨hw, h4, rfl, rfl, rfl, _, hs, by omega, rfl, rfl, rfl⟩
    · exact ⟨hw, h4, rfl, rfl, by omega, _, hs, by omega, rfl, rfl⟩
  by_cases h5 : u.w < 16
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5] at hi
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    exact ⟨by omega, h5, rfl, rfl, rfl, _, hi, rfl, rfl, rfl, rfl⟩
  by_cases h6 : u.w < 20
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6] at hi
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
    dsimp only
    have ht : i / (u.iters + 1) < u.tokens := Nat.div_lt_of_lt_mul hi
    have hr : i % (u.iters + 1) < u.iters + 1 := Nat.mod_lt _ (by omega)
    have hd : 7 + i = 7 + (u.iters + 1) * (i / (u.iters + 1)) + i % (u.iters + 1) := by have := Nat.div_add_mod i (u.iters + 1); omega
    split
    · next hz => exact ⟨by omega, h6, rfl, rfl, _, ht, by omega, by rw [hz]⟩
    split
    · next hz => exact ⟨by omega, h6, rfl, _, ht, rfl, by omega, by rw [hz]⟩
    · exact ⟨by omega, h6, _, ht, _, by omega, by omega, rfl, hd, rfl⟩
  · rw [ite_eq_right (show ¬(u.w = 0 ∨ u.w = 1) by omega), ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6] at hi; omega

theorem at_tail {j : Nat} {x : Tag × Spot} (h : u.tail j = some x) : u.At (7 + u.turns + j) x := by
  have key : ∀ {n}, u.ticks → 7 + u.turns + j = 7 + u.turns + (if u.w < 12 then 1 else 0) + n → u.gate n = some x → u.At (7 + u.turns + j) x := by
    intro n ht hj h
    cases n with
    | zero =>
      simp only [gate, Option.some.injEq] at h
      subst h; split <;> exact ⟨by omega, rfl⟩
    | succ n =>
      simp only [gate] at h
      split at h
      · split at h <;> cases h; exact ⟨by omega, rfl⟩
      unfold round at h
      split at h
      · next hf =>
        cases h
        split
        · next hg => exact ⟨ht, n, hj, by simp only [fine, Bool.and_eq_true]; exact ⟨hf, hg⟩, rfl, rfl, rfl⟩
        · next hg => exact ⟨ht, rfl, n, hj, hf, by simpa using hg, rfl⟩
      split at h
      · cases h; exact ⟨by omega, rfl⟩
      split at h
      · cases h; exact ⟨by omega, rfl⟩
      · cases h
  unfold tail at h
  split at h
  · split at h
    · next h0 =>
      cases h; subst h0
      split
      · next h3 => exact ⟨h3, rfl, rfl⟩
      · exact ⟨by omega, rfl⟩
    · split at h <;> cases h; exact ⟨by omega, rfl⟩
  · next h1 =>
    split at h
    · next h2 =>
      split at h
      · next h0 => cases h; subst h0; exact ⟨by omega, h2, rfl, rfl, rfl⟩
      · exact key (.inl ⟨by omega, h2⟩) (by rw [ite_eq_left h2]; omega) h
    · next h2 => exact key (.inr (by omega)) (by rw [ite_eq_right h2]; omega) h

theorem at_of {j : Nat} {x : Tag × Spot} (hw : u.w < 24) (h : u.sched j = some x) : u.At j x := by
  unfold sched at h
  split at h
  · next hj => cases h; exact at_early hj
  split at h
  · next h1 h2 => cases h; have := at_turn hw h2; rwa [show 7 + (j - 7) = j by omega] at this
  · next h1 h2 => have := at_tail h; rwa [show 7 + u.turns + (j - 7 - u.turns) = j by omega] at this
end Who
end Lachesis.MegaMhc
