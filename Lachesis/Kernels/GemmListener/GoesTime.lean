import Kernels.GemmListener.Events

/-! # A time for each entry

What a wait needs of other threads has an earlier time than the wait. A square goes: the loading warp gives the word to ask; the asking warp asks and all may read; then step for step the loads, the listeners (behind them by their lines in the text), and the products; and the storing warps last, but for what they read of the answer, which nobody waits for before the square after the next.
-/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch}

/-- Where in its square an entry of warp `w` in a block of rank `r` falls. -/
def local_ (k : KLaunch) (r w : Nat) (x : Entry) : Nat :=
  if w = 2 then if x.j = 0 then 0 else if x.j ≤ steps k then 2 * x.j + 1 else 2 * steps k + 3
  else if w = 1 then 1
  else if w = 0 then
    if x.j = 0 then if x.i < 1034 then 2 else if r % 2 = 0 then if x.i < 1035 then 2 else if x.i < 1087 then 3 else 5 else if x.i < 1074 then 2 else if x.i < 1087 then 4 else 5
    else if x.j ≤ steps k then 2 * x.j + 2 else 2 * steps k + 3
  else if w = 3 then if x.j ≤ steps k then 2 * x.j + 1 else 2 * steps k + 3
  else 2 * steps k + 4

/-- When a thread comes to an entry. -/
def phase (k : KLaunch) (r w : Nat) (x : Entry) : Nat := if x.v = 0 then 0 else 1 + (x.v - 1) * (2 * steps k + 5) + local_ k r w x
def tau (k : KLaunch) (r w : Nat) (x : Entry) : Nat := 2048 * phase k r w x + x.i

variable {c w l W V : Nat} {a : Nat → Nat} {x y : Entry}

/-- The parts of a list. -/
theorem mem_acts : x ∈ acts k c w l W a V ↔ x ∈ opening k c w l W ∨ x ∈ before w ∨ (∃ v < V, x ∈ visit k c w l W a v) ∨ x ∈ closing k c w V := by
  simp only [acts, List.mem_append, mem_loop, Nat.zero_le, true_and, Nat.zero_add, or_assoc]

theorem mem_ite {α : Type} {p : Prop} [Decidable p] {l l' : List α} {z : α} : z ∈ (if p then l else l') ↔ p ∧ z ∈ l ∨ ¬p ∧ z ∈ l' := by split <;> simp [*]

local macro "num" : tactic => `(tactic| (dsimp only; omega))

/-- Where a square's entries lie. -/
theorem mem_visit (h : x ∈ visit k c w l W a V) : x.v = V + 1 ∧ x.i < 1958 ∧ (w = 2 ∧ x.j ≤ steps k + 1 ∨ w = 1 ∧ x.j = 0 ∨ w = 0 ∧ x.j ≤ steps k + 1 ∧ x.i < 1034 ∨ 4 ≤ w ∧ x.j = 0 ∨ w = 3 ∧ x.j ≤ steps k + 1) := by
  have h1 := (run_visit k c w l W a V).at h
  have hv : x.v = V + 1 := by have := h1.1; have := h1.2.1; unfold Spot.le at *; dsimp only at *; omega
  refine ⟨hv, ?_⟩
  clear h1
  unfold visit at h
  split at h
  · rename_i hw
    unfold loading at h; dsimp only at h
    simp only [List.mem_append, mem_loop, mem_ite, reading, load1, List.mem_cons, List.not_mem_nil, or_false, and_false, Matrix.cons_val] at h
    rcases h with (((⟨-, rfl | rfl⟩ | rfl) | ⟨j, -, hj, h⟩) | rfl) | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by num, .inl ⟨hw, by simp⟩⟩
    · exact ⟨by num, .inl ⟨hw, by simp⟩⟩
    · exact ⟨by num, .inl ⟨hw, by simp⟩⟩
    · have : x.i < 548 ∧ x.j = j + 1 := by
        rcases h with (((rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ <;> refine ⟨?_, rfl⟩ <;> dsimp only <;> (repeat' split) <;> omega
      exact ⟨by omega, .inl ⟨hw, by omega⟩⟩
    all_goals exact ⟨by num, .inl ⟨hw, Nat.le_refl _⟩⟩
  split at h
  · rename_i hw
    refine (?_ : x.i < 1958 ∧ x.j ≤ steps k + 1).imp_right fun h => .inr (.inr (.inr (.inr ⟨hw.1, h⟩)))
    unfold listening at h; dsimp only at h
    simp only [List.mem_append, mem_loop, mem_ite, reading, hear1, List.mem_cons, List.not_mem_nil, or_false, and_false, Matrix.cons_val] at h
    rcases h with ⟨j, -, hj, h⟩ | rfl | rfl | rfl | rfl | rfl
    · have : x.i < 1958 ∧ x.j = j + 1 := by
        rcases h with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, rfl⟩ <;> dsimp only <;> omega
      omega
    all_goals exact ⟨by num, Nat.le_refl _⟩
  split at h
  · rename_i hw
    unfold asking at h; dsimp only at h
    simp only [List.mem_append, mem_ite, reading, List.mem_cons, List.not_mem_nil, or_false, and_false, Matrix.cons_val] at h
    refine (?_ : x.i < 1958 ∧ x.j = 0).imp_right fun h => .inr (.inl ⟨hw.1, h⟩)
    rcases h with ((((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by num, rfl⟩
  split at h
  · rename_i hw
    unfold multiplying at h; dsimp only at h
    refine (?_ : x.i < 1034 ∧ x.j ≤ steps k + 1).elim fun h h' => ⟨by omega, .inr (.inr (.inl ⟨hw, h', h⟩))⟩
    split at h
    · simp only [List.mem_append, mem_loop, reading, mul1, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false, Matrix.cons_val] at h
      rcases h with (((rfl | rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨j, -, hj, h⟩) | rfl | rfl
      iterate 7 exact ⟨by num, by simp⟩
      · rcases h with ((rfl | rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by num, by dsimp only; omega⟩
      all_goals exact ⟨by num, Nat.le_refl _⟩
    · simp only [reading, List.mem_cons, List.not_mem_nil, or_false, Matrix.cons_val] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by num, by simp⟩
  split at h
  · rename_i hw
    refine (?_ : x.i < 1958 ∧ x.j = 0).imp_right fun h => .inr (.inr (.inr (.inl ⟨hw, h⟩)))
    unfold storing at h; dsimp only at h
    simp only [List.mem_append] at h
    have hr {m i' : Nat} {F : List Entry} {n : Nat} {p : Nat} (hc : Counted (V + 1, 0, p) m F n (V + 1, 0, i')) (hi : i' ≤ 1958) (h : x ∈ F) : x.i < 1958 ∧ x.j = 0 := by
      obtain ⟨h1, h2, -⟩ := hc.at h
      unfold Spot.le at h1 h2; dsimp only at h1 h2; omega
    rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact hr (run_reading (i := ![1143, 1146, 1155, 1156, 1160]) (q := 1161) (by decide)) (by decide) h
    · exact hr (run_scaleRow k c w l a) (by decide) h
    · exact hr (run_scaleCol k c w l a) (by decide) h
    · obtain rfl := List.mem_singleton.1 h; exact ⟨by num, rfl⟩
    · exact hr (run_scales k) (by decide) h
    · exact hr (run_scaled k c w l a (by decide) (by decide) (by decide)) (by decide) h
    · exact hr (run_copied k c w a (by decide)) (by decide) h
    · exact hr (run_scales k) (by decide) h
    · exact hr (run_scaled k c w l a (by decide) (by decide) (by decide)) (by decide) h
    · exact hr (run_copied k c w a (by decide)) (by decide) h
    · exact hr (run_scales k) (by decide) h
    · exact hr (run_scaled k c w l a (by decide) (by decide) (by decide)) (by decide) h
    · exact hr (run_copied k c w a (by decide)) (by decide) h
    · exact hr (run_scales k) (by decide) h
    · exact hr (run_scaled k c w l a (by decide) (by decide) (by decide)) (by decide) h
    · exact hr (run_copied k c w a (by decide)) (by decide) h
  · cases h

/-- What ends a list. -/
theorem mem_closing (h : x ∈ closing k c w V) : x.v = V + 1 ∧ x.j = 0 ∧ x.i < 1089 ∧ (w = 2 ∨ w = 1 ∧ rk k c = 0 ∨ w = 0 ∧ 1034 ≤ x.i) := by
  unfold closing at h; dsimp only at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hi
    exact ⟨rfl, rfl, by dsimp only; omega, .inl ‹_›⟩
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl, by num, .inr (.inl ‹_›)⟩
  split at h
  · refine (?_ : x.v = V + 1 ∧ x.j = 0 ∧ x.i < 1089 ∧ 1034 ≤ x.i).imp_right fun h => ⟨h.1, h.2.1, .inr (.inr ⟨‹_›, h.2.2⟩)⟩
    simp only [List.mem_append, mem_ite, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, and_false] at h
    rcases h with (((rfl | ⟨-, i, hi, rfl⟩ | ⟨-, rfl⟩) | rfl | rfl | rfl) | ⟨-, rfl⟩) | rfl
    · exact ⟨rfl, rfl, by num, by num⟩
    · exact ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩
    all_goals exact ⟨rfl, rfl, by num, by num⟩
  · cases h

/-- What begins a list. -/
theorem mem_first (h : x ∈ opening k c w l W ∨ x ∈ before w) : x.v = 0 ∧ x.j = 0 ∧ x.i < 1958 := by
  rcases h with h | h
  · obtain ⟨h1, h2, -⟩ := (run_opening k c w l W).at h
    unfold Spot.le at h1 h2; dsimp only at h1 h2; omega
  · unfold before at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, op] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by num⟩
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, op] at h
        rcases h with rfl | rfl <;> exact ⟨rfl, rfl, by num⟩
      · cases h

/-- Where an entry lies. -/
theorem zone (h : x ∈ acts k c w l W a V) : x.i < 1958 ∧ (x.v = 0 ∧ x.j = 0 ∨
    0 < x.v ∧ x.v ≤ V ∧ (w = 2 ∧ x.j ≤ steps k + 1 ∨ w = 1 ∧ x.j = 0 ∨ w = 0 ∧ x.j ≤ steps k + 1 ∧ x.i < 1034 ∨ 4 ≤ w ∧ x.j = 0 ∨ w = 3 ∧ x.j ≤ steps k + 1) ∨
    x.v = V + 1 ∧ x.j = 0 ∧ (w = 2 ∨ w = 1 ∧ rk k c = 0 ∨ w = 0 ∧ 1034 ≤ x.i)) := by
  rcases mem_acts.1 h with h | h | ⟨v, hv, h⟩ | h
  · have := mem_first (.inl h); exact ⟨this.2.2, .inl ⟨this.1, this.2.1⟩⟩
  · have := mem_first (k := k) (c := c) (l := l) (W := W) (.inr h); exact ⟨this.2.2, .inl ⟨this.1, this.2.1⟩⟩
  · obtain ⟨h1, h2, h3⟩ := mem_visit h; exact ⟨h2, .inr (.inl ⟨by omega, by omega, h3⟩)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_closing h; exact ⟨by omega, .inr (.inr ⟨h1, h2, h4⟩)⟩

theorem local_lt (r : Nat) (hS : 0 < steps k) (x : Entry) : local_ k r w x ≤ 2 * steps k + 4 := by unfold local_; (repeat' split) <;> omega

/-- Squares do not overlap. -/
theorem square_le {m n S : Nat} (h : m < n) : m * S + S ≤ n * S := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right S h

/-- **Times go up along a list.** -/
theorem tau_lt (hS : 0 < steps k) (hx : x ∈ acts k c w l W a V) (hy : y ∈ acts k c w l W a V) (h : x.lt y) : tau k (rk k c) w x < tau k (rk k c) w y := by
  obtain ⟨i1, h1⟩ := zone hx; obtain ⟨i2, h2⟩ := zone hy
  have lx := local_lt (w := w) (rk k c) hS x
  unfold tau phase
  rcases h with h | ⟨hv, h⟩
  · rw [ite_eq_right (show ¬y.v = 0 by omega)]
    by_cases hx0 : x.v = 0
    · rw [ite_eq_left hx0]; omega
    · rw [ite_eq_right hx0]
      have := square_le (S := 2 * steps k + 5) (show x.v - 1 < y.v - 1 by omega)
      omega
  · rw [← hv]
    by_cases hx0 : x.v = 0
    · simp only [hx0, ↓reduceIte]; omega
    · simp only [hx0, ↓reduceIte]
      suffices local_ k (rk k c) w x < local_ k (rk k c) w y ∨ local_ k (rk k c) w x = local_ k (rk k c) w y ∧ x.i < y.i by omega
      unfold local_
      by_cases w2 : w = 2
      · simp only [w2, ↓reduceIte]; (repeat' split) <;> omega
      by_cases w1 : w = 1
      · simp only [w1, ↓reduceIte, OfNat.one_ne_ofNat]; exact .inr ⟨trivial, by omega⟩
      by_cases w0 : w = 0
      · simp only [w0, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one]; (repeat' split) <;> omega
      by_cases w3 : w = 3
      · simp only [w3, ↓reduceIte, show ¬3 = 2 by decide, show ¬3 = 1 by decide, show ¬3 = 0 by decide]; (repeat' split) <;> omega
      · simp only [w0, w1, w2, w3, ↓reduceIte]; exact .inr ⟨trivial, by omega⟩
end Lachesis.GemmListener
