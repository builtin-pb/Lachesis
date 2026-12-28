import Kernels.GemmListener.GoesSeats
import Kernels.GemmListener.GoesMeet

/-! # The barriers in shared memory let the first of their waits go -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

theorem phase_le {r w : Nat} {y : Entry} (hS : 0 < steps k) {v : Nat} (h : y.v = v + 1) : 1 + v * (2 * steps k + 5) ≤ phase k r w y ∧ phase k r w y < 1 + v * (2 * steps k + 5) + (2 * steps k + 5) := by
  have := local_lt (w := w) r hS y
  unfold phase; rw [ite_eq_right (by omega), h, Nat.add_sub_cancel]; omega

theorem tau_of_phase {r w r' w' : Nat} {x y : Entry} (hy : y.i < 1958) (h : phase k r w y < phase k r' w' x) : tau k r w y < tau k r' w' x := by unfold tau; omega

/-- Entries of earlier squares are earlier. -/
theorem tau_square {r w r' w' : Nat} {x y : Entry} (hS : 0 < steps k) (hy : y.i < 1958) {v v' : Nat} (h : y.v = v + 1) (h' : x.v = v' + 1) (hv : v < v') : tau k r w y < tau k r' w' x := by
  have h1 := (phase_le (r := r) (w := w) hS h).2; have h2 := (phase_le (r := r') (w := w') hS h').1
  have := square_le (S := 2 * steps k + 5) hv
  exact tau_of_phase hy (by omega)

namespace Wd
theorem ok_named {w : Wd} {c w' l W V m : Nat} {x : Entry} (h : Stay k c w' l W V x w m) : (w.mode k).named = false := by cases h <;> rfl
end Wd

namespace World
variable {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {W : World k d {e // D e}} {t : Thread k} {x : Entry} {w : Wd} {m : Nat}

theorem stay_ok {E : Type} (W : World k d E) {t : Thread k} {x : Entry} {w : Wd} {m : Nat} (h : Stay k t.1 (wp t) (ln t) (el t) (W.sq (clu t)) x w m) : w.Ok k ∧ w.blk = t.1 ∧ x.v ≠ 0 := by
  have hc := t.1.isLt
  cases h with
  | asked _ hr _ h | go _ hr _ h => exact ⟨⟨hc, hr, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | back _ hr h => exact ⟨⟨hc, hr, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | empty _ _ _ h => exact ⟨⟨hc, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | ans _ h => exact ⟨⟨hc, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | tfull _ _ h => exact ⟨⟨hc, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | emptied _ _ h => exact ⟨⟨hc, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | full _ _ h => exact ⟨⟨hc, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | tempty _ hr h => exact ⟨⟨hc, hr, Nat.mod_lt _ (by decide)⟩, rfl, by omega⟩
  | gone _ h => exact ⟨hc, rfl, by omega⟩

/-- What a filling of eight before is, among the squares. -/
theorem back8 {S g : Nat} (hS : 0 < S) (v j : Nat) (hg : v * S + j = g + 8) (hj : j ≤ S ∨ j < 8) : ∃ v' j', g = v' * S + j' ∧ j' < S ∧ (v' = v ∧ j = j' + 8 ∨ v' < v) := by
  refine ⟨g / S, g % S, by rw [Nat.mul_comm]; exact (Nat.div_add_mod g S).symm, Nat.mod_lt _ hS, ?_⟩
  have h1 : g = g / S * S + g % S := by rw [Nat.mul_comm]; exact (Nat.div_add_mod g S).symm
  have h2 := Nat.mod_lt g hS
  rcases Nat.lt_trichotomy (g / S) v with h | h | h
  · exact .inr h
  · rw [h] at h1; exact .inl ⟨h, by omega⟩
  · exfalso
    have := square_le (S := S) h
    omega

/-- **A phase that a wait needs has earlier entries only.** -/
theorem stay_fill {E : Type} (W : World k d E) {t : Thread k} {x : Entry} {w : Wd} {j p : Nat} (h : Stay k t.1 (wp t) (ln t) (el t) (W.sq (clu t)) x w (j + 1)) (hp : p < (w.mode k).slots) :
    ∃ u y, W.Fills t w j p u y ∧ tau k (rk k u.1) (wp u) y < tau k (rk k t.1) (wp t) x := by
  have hS := W.set.steps_pos
  have yi {u : Thread k} {y : Entry} {w j p} (F : W.Fills t w j p u y) : y.i < 1958 := (zone F.mem).1
  generalize hm : j + 1 = m at h
  cases h with
  | @asked v hw hr hv h =>
    obtain ⟨u, y, F, h1, h2⟩ := W.asked_seat t (v := v - 2) hr (by omega) hp
    rw [show (v - 2) % 2 = v % 2 by omega, show (v - 2) / 2 = j by omega] at F
    exact ⟨u, y, F, tau_square hS (yi F) h2 h.1 (by omega)⟩
  | @empty v i hw hv hi h =>
    generalize hg : v * steps k + i = g at *
    obtain ⟨v', j', h1, h2, h3⟩ := back8 hS v i (g := g - 8) (by omega) (.inl (by omega))
    obtain ⟨u, y, F, h4, h5, h6⟩ := W.empty_seat t (v := v') (j := j') (by omega) h2 hp
    rw [← h1, show (g - 8) % 8 = g % 8 by omega, show (g - 8) / 8 = j by omega] at F
    refine ⟨u, y, F, tau_of_phase (yi F) ?_⟩
    rcases h3 with ⟨rfl, h3⟩ | h3
    · unfold phase local_; rw [h5, h.1, hw, h6, h.2.1]
      rcases h4 with h4 | h4 <;> rw [h4] <;>
        simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, Nat.succ_ne_zero, show ¬3 = 2 by decide, show ¬3 = 1 by decide, show ¬3 = 0 by decide, show j' + 1 ≤ steps k by omega, show i + 1 ≤ steps k by omega] <;>
        omega
    · have := (phase_le (r := rk k u.1) (w := wp u) hS h5).2; have := (phase_le (r := rk k t.1) (w := wp t) hS h.1).1
      have := square_le (S := 2 * steps k + 5) h3
      omega
  | @ans v hv h =>
    obtain rfl : j = v / 2 := by omega
    obtain ⟨u, y, F, h1, h2, h3⟩ := W.ans_seat t (v := v) hv hp
    refine ⟨u, y, F, ?_⟩
    unfold tau phase local_; rw [h2, h.1, h1]
    rcases h.2 with ⟨hw, hj, hi⟩ | ⟨hw, -, hj, hi⟩ | ⟨hw, hj, hi⟩ | ⟨hw, hj, hi⟩ | ⟨hw, -, -, hj, hi⟩
    · rw [hw, hj]; simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.succ_ne_zero, show ¬steps k + 1 ≤ steps k by omega]; omega
    · rw [hw, hi]; simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.succ_ne_zero]; omega
    · rw [hw, hj, hi]; simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Nat.zero_ne_one, Nat.succ_ne_zero, show 855 < 1034 by decide]; omega
    · simp only [show ¬wp t = 2 by omega, show ¬wp t = 1 by omega, show ¬wp t = 0 by omega, show ¬wp t = 3 by omega, ↓reduceIte, OfNat.one_ne_ofNat, Nat.succ_ne_zero]; omega
    · rw [hw, hj]; simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.succ_ne_zero, show ¬3 = 2 by decide, show ¬3 = 1 by decide, show ¬3 = 0 by decide, show ¬steps k + 1 ≤ steps k by omega]; omega
  | @go v hw hr hv h =>
    obtain rfl : j = v / 2 := by omega
    obtain ⟨u, y, F, h1, h2, h3⟩ := W.go_seat t (v := v) hr hv hp
    refine ⟨u, y, F, tau_of_phase (yi F) ?_⟩
    unfold phase local_; rw [h2, h.1, h1, hw, h3]
    simp only [↓reduceIte, OfNat.one_ne_ofNat, Nat.succ_ne_zero]; omega
  | @back v hw hr h =>
    obtain ⟨u, y, F, h2⟩ := W.back_seat t (v := v - 2) hr (by omega) hp
    rw [show (v - 2) % 2 = v % 2 by omega, show (v - 2) / 2 = j by omega] at F
    rcases h with ⟨hv, h, -⟩ | ⟨h, -, h'⟩
    · exact ⟨u, y, F, tau_square hS (yi F) h2 h (by omega)⟩
    · exact ⟨u, y, F, tau_square hS (yi F) h2 h (by omega)⟩
  | @full v i hv hi h =>
    obtain rfl : j = (v * steps k + i) / 8 := by omega
    obtain ⟨u, y, F, h2, h3, h1⟩ := W.full_seat t hv hi hp
    refine ⟨u, y, F, ?_⟩
    -- a load has the earlier line, a partner's listener the earlier half of the step
    unfold tau phase local_; rw [h2, h.1, h3, h.2.1]
    rcases h1 with ⟨h1, hy⟩ | ⟨hr, h1⟩ <;> rcases h.2.2 with ⟨hw, -, hx⟩ | ⟨hw, -, hr', hx⟩ <;> rw [h1, hw] <;>
      simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, Nat.succ_ne_zero, show ¬3 = 2 by decide, show ¬3 = 1 by decide, show ¬3 = 0 by decide, show i + 1 ≤ steps k by omega]
    · omega
    · omega
    · have := yi F; omega
    · have := yi F; omega
  | @tempty v hw hr h =>
    obtain ⟨u, y, F, -, h2⟩ := W.tempty_seat t (v := v - 4) hr (by rcases h with h | ⟨-, -, i, h⟩ <;> omega) hp
    rw [show (v - 4) % 4 = v % 4 by omega, show (v - 4) / 4 = j by omega] at F
    rcases h with ⟨hv, h, -⟩ | ⟨h, -, i, h'⟩
    · exact ⟨u, y, F, tau_square hS (yi F) h2 h (by omega)⟩
    · exact ⟨u, y, F, tau_square hS (yi F) h2 h (by omega)⟩
  | @tfull v hw hv h =>
    obtain rfl : j = v / 4 := by omega
    obtain ⟨u, y, F, h1, h2, h3⟩ := W.tfull_seat t (v := v) hv hp
    refine ⟨u, y, F, tau_of_phase (yi F) ?_⟩
    unfold phase local_; rw [h2, h.1, h1, h3]
    simp only [show ¬wp t = 2 by omega, show ¬wp t = 1 by omega, show ¬wp t = 0 by omega, show ¬wp t = 3 by omega, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, Nat.succ_ne_zero, show ¬steps k + 1 ≤ steps k by omega]; omega
  | @emptied i hw hi h =>
    generalize hg : W.sq (clu t) * steps k + i = g at *
    obtain ⟨v', j', h1, h2, h3⟩ := back8 hS (W.sq (clu t)) i (g := g - 8) (by omega) (.inr hi)
    obtain ⟨u, y, F, h4, h5, h6⟩ := W.empty_seat t (v := v') (j := j') (by omega) h2 hp
    rw [← h1, show (g - 8) % 8 = g % 8 by omega, show (g - 8) / 8 = j by omega] at F
    exact ⟨u, y, F, tau_square hS (yi F) h5 h.1 (by omega)⟩
  | gone hw h =>
    obtain rfl : j = 0 := by omega
    obtain ⟨u, y, F, h1, h2, h3, h4, h5⟩ := W.gone_seat t hp
    refine ⟨u, y, F, tau_of_phase (yi F) ?_⟩
    have h6 := W.set.rk_lt t.1
    unfold phase local_; rw [h3, h.1, h2, hw, h4, h.2.1, h.2.2, h5, h1]
    unfold mate
    by_cases hr : rk k t.1 % 2 = 0
    · simp [hr, show (rk k t.1 + 1) % 2 = 1 by omega]
    · simp [show rk k t.1 % 2 = 1 by omega, show (rk k t.1 - 1) % 2 = 0 by omega]
end World
end Lachesis.GemmListener
