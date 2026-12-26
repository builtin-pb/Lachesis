import Kernels.MegaMoeEightGpus.StageZ

/-! # Where a thread of the matrix work is in its round, line by line

What a returned wait has heard is in `StageZ.lean`, by steps and rounds: `full_heard`, `empty_heard`, `tfull_heard`, `tempty_heard`. The plans and their words are in `StageP.lean`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Where in its round a thread is: in the lines from the first to the second, the number of the third counts the round's steps that are over, and the fourth how many more it has waited for. -/
def inL : List (Nat × Nat × Nat × Nat) := [(1380, 1396, 119969, 0), (1396, 1429, 119969, 1), (1705, 1712, 125088, 0), (1712, 1771, 125088, 1), (1771, 1832, 125088, 2), (1832, 1893, 125088, 3), (1893, 1952, 125088, 4),
  (2176, 2182, 129440, 0), (2182, 2281, 129440, 1), (2281, 2377, 129440, 2), (2514, 2520, 133280, 0), (2520, 2547, 133280, 1), (2547, 2574, 133280, 2), (2574, 2601, 133280, 3), (2601, 2626, 133280, 4)]
/-- And those before them. -/
def preL : List (Nat × Nat) := [(1222, 1227), (1288, 1380), (1637, 1705), (2100, 2176), (2491, 2514)]

/-- A loop's lines behind its wait for a task. -/
def workL (w r : Nat) : List (Nat × Nat) := bif Nat.beq w 4 then [(1222, 1227), (1288, 1450)] else bif Nat.beq w 5 then [(1637, 1952)] else bif Nat.beq r 0 then [(1974, 2094), (2100, 2377)] else [(2394, 2485), (2491, 2626)]
theorem inL_ok : (inL.all fun (a, b, v, x) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && Nat.blt (a + j) 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with
    | some (.by_ vs R d) => within (workL w r) (a + j) && Nat.beq d x && vs.any (Nat.beq v) && ([56, 24].all fun M => (R M).all fun y => Nat.ble (y + x) M) && (!Nat.beq v 125088 || (vs.any (Nat.beq 125089) && [56, 24].all fun M => (R M).all fun y => Nat.beq (y % 4) 0)) && (!Nat.beq v 129440 || (vs.any (Nat.beq 129441) && [56, 24].all fun M => (R M).all fun y => Nat.beq (y % 2) 0)) && (!Nat.beq v 133280 || [56, 24].all fun M => (R M).all fun y => Nat.beq (y % 4) 0)
    | some .dead => true
    | _ => false)) = true := by decide +kernel
/-- Where the table says that `J` of the round's steps are over, or all of all rounds. -/
def sideOk (l : List (Nat × Nat)) (J : Option Nat) : Bool := l.all fun (a, b) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && Nat.blt (a + j) 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with
    | some (.at_ J') => decide (J = some J')
    | some .over => J.isNone
    | _ => false)
theorem preL_ok : sideOk preL (some 0) = true := by decide +kernel

namespace World
theorem side_at {l : List (Nat × Nat)} {J : Option Nat} (ok : sideOk l J = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within l (W.pc t i) = true) :
    W.pc t i < tlen ∧ (4 ≤ wp t ∧ wp t ≤ 6) ∧ ∃ s, standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some s ∧ (match some s with | some (.at_ J') => decide (J = some J') | some .over => J.isNone | _ => false) = true := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h3.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
  refine ⟨h3.1.2, h4.1, ?_⟩
  have h5 := h4.2
  cases hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) with
  | none => rw [hs] at h5; cases h5
  | some s => rw [hs] at h5; exact ⟨s, rfl, h5⟩

/-- **Before a round's steps** none of them is over. -/
theorem step_pre {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within preL (W.pc t i) = true) : ∃ n, rnd W t i = n + 1 ∧ stp W t i = begins W t.1 n := by
  obtain ⟨hl, hw, s, hs, h5⟩ := side_at preL_ok hi hp h
  have h7 := stands hw hi.le hp hl hs
  cases s with
  | at_ J => simp only [decide_eq_true_eq, Option.some.injEq] at h5; subst h5; exact h7
  | _ => cases h5

/-- **A thread's steps by its rounds.** -/
theorem step_in {t : Thread k} {i a b v x : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (a, b, v, x) ∈ inL) (ha : a ≤ W.pc t i) (hb : W.pc t i < b) :
    ∃ n, rnd W t i = n + 1 ∧ stp W t i = begins W t.1 n + W.ρ t i v + x ∧ W.ρ t i v + x ≤ lenAt W t.1 n ∧ (v = 125088 → 4 ∣ W.ρ t i v ∧ W.ρ t i 125089 = W.ρ t i v) ∧ (v = 129440 → 2 ∣ W.ρ t i v ∧ W.ρ t i 129441 = W.ρ t i v) ∧ (v = 133280 → 4 ∣ W.ρ t i v) := by
  have h := List.all_eq_true.1 inL_ok _ hx
  simp only at h
  have h := List.all_eq_true.1 h (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h1
  obtain ⟨hw, h2⟩ := h1
  split at h2
  rotate_left
  · rename_i hs; exact (stands hw hi.le hp h.1.2 hs).elim
  · cases h2
  rename_i vs R x' hs
  obtain ⟨n, y, h5, h3, h4, h6'⟩ := stands hw hi.le hp h.1.2 hs
  have hM : lenAt W t.1 n ∈ [56, 24] := by rcases len_two W t.1 n with h | h <;> rw [h] <;> simp
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h2
  obtain ⟨⟨⟨⟨⟨⟨h0, rfl⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h2
  have ev : ∀ {u}, vs.any (Nat.beq u) = true → W.ρ t i u = y := fun {u} h => by
    obtain ⟨u', g1, g2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at g2; exact g2 ▸ h4 u' g1
  have e := ev h6
  have g1 := h7 _ hM y h3
  refine ⟨n, h5, by rw [e, h6']; simp only [begins]; omega, by rw [e]; exact g1, fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨g3, g4⟩ := h8.resolve_left fun h => h hv
    rw [e]; exact ⟨Nat.dvd_of_mod_eq_zero (g4 _ hM y h3), ev g3⟩
  · obtain ⟨g3, g4⟩ := h9.resolve_left fun h => h hv
    rw [e]; exact ⟨Nat.dvd_of_mod_eq_zero (g4 _ hM y h3), ev g3⟩
  · rw [e]; exact Nat.dvd_of_mod_eq_zero (h10.resolve_left (fun h => h hv) _ hM y h3)
end World
end Lachesis.MegaMoeEightGpus
