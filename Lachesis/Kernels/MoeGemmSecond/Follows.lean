import Kernels.MoeGemmSecond.Follow2
import Kernels.MoeGemmSecond.Follow1
import Kernels.MoeGemmSecond.Walk3
import Kernels.MoeGemmSecond.Walk3a
import Kernels.MoeGemmSecond.Walk3b
import Kernels.MoeGemmSecond.Walk3c
import Kernels.MoeGemmSecond.Walk3d
import Kernels.MoeGemmSecond.Walk3e
import Kernels.MoeGemmSecond.Walk3f

/-! # The warps that store run as their trace says, and so does every thread -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry}

theorem w3_search (h : Setup k d) {m i it I w : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 1309 m 4 (b3_1309 t G it i w) F) (hend : tiles k ≤ i → Gone k d t 1727 m 4 [(14, w), (17, w - 4)] F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 1257 m 4 (b3_1257 t G it i w) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, w3_found h hi hI hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, w3_end h hi hI hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := w3_search h hi hI hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, w3_next h hi hI hb (by omega) (by omega) (.sel kp c)⟩

theorem w3_tile_e (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) {i G it μ ρ ω X Y m : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it))
    (next : Gone k d t 1249 (m + 96) 4 (b3_1249 t G it 4) F) : Gone k d t 1309 m 4 (b3_1309 t G it i 4) (steps (step3 k t.1 4 e) 8 (8 * it) ++ F) := by
  obtain ⟨n, c⟩ := next
  rw [steps8 _ 0]; simp only [List.append_assoc]
  exact ⟨_, .sel kp <| w3_place h hb hG hT <| .sel kp <| w3_0e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_1e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_2e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_3e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_4e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_5e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_6e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_7e h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_again h (.sel kp c)⟩

theorem w3_tile_n (h : Setup k d) {W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) {i G it μ ρ ω X Y m : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 12 * (8 * it))
    (next : Gone k d t 1249 (m + 96) 4 (b3_1249 t G it 4) F) : Gone k d t 1309 m 4 (b3_1309 t G it i 4) (steps (step3 k t.1 4 e) 8 (8 * it) ++ F) := by
  obtain ⟨n, c⟩ := next
  rw [steps8 _ 0]; simp only [List.append_assoc]
  exact ⟨_, .sel kp <| w3_place h hb hG hT <| .sel kp <| w3_0n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_1n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_2n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_3n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_4n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_5n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_6n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_7n h hE he hW hw hi hb hG hT (by omega) <| .sel kp <| w3_again h (.sel kp c)⟩

theorem w3_tile_o (h : Setup k d) {e : Prop} [Decidable e] {w : Nat} (hw5 : 4 < w ∧ w < 8) (hw : t.2.val / 32 = w) {i G it μ ρ ω X Y m : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hm : m = 5 + 11 * (8 * it))
    (next : Gone k d t 1249 (m + 88) 4 (b3_1249 t G it w) F) : Gone k d t 1309 m 4 (b3_1309 t G it i w) (steps (step3 k t.1 w e) 8 (8 * it) ++ F) := by
  obtain ⟨n, c⟩ := next
  rw [steps8 _ 0]; simp only [List.append_assoc]
  exact ⟨_, .sel kp <| w3_place h hb hG hT <| .sel kp <| w3_0o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_1o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_2o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_3o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_4o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_5o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_6o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_7o h (e := e) hw hw5 hi hb hG hT (by omega) <| .sel kp <| w3_again h (.sel kp c)⟩

theorem w3_tiles4 (h : Setup k d) {W : Nat} (hW : W = Elected k t.1 (wp t)) (hw : t.2.val / 32 = 4) (hend : Gone k d t 1727 (5 + 12 * (8 * its k t.1)) 4 [(14, 4), (17, 0)] F) :
    ∀ f it G I, it + f = its k t.1 → (I + 1) % 4294967296 = it → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 1249 (5 + 12 * (8 * it)) 4 (b3_1249 t G I 4) (steps (step3 k t.1 4 (ln t = W)) (8 * f) (8 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G I hf hI hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w3_search (w := 4) (F := F) h rfl hI hb (m := 5 + 12 * (8 * it)) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega))
      (fun _ => by rw [show it = its k t.1 from hf]; exact hend) (31 - G) G (by omega) hp
    exact ⟨_, w3_head h rfl hI hb hG (.sel kp c)⟩
  | succ f ih =>
    intro it G I hf hI hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 1309 (5 + 12 * (8 * it)) 4 (b3_1309 t G it (t.1.val + 148 * it) 4) (steps (step3 k t.1 4 (ln t = W)) (8 * (f + 1)) (8 * it) ++ F) := fun G hG => by
      have e : steps (step3 k t.1 4 (ln t = W)) (8 * (f + 1)) (8 * it) = steps (step3 k t.1 4 (ln t = W)) 8 (8 * it) ++ steps (step3 k t.1 4 (ln t = W)) (8 * f) (8 * (it + 1)) := by
        rw [show 8 * (f + 1) = 8 + 8 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      obtain ⟨μ, ρ, ω, X, Y, hT⟩ := hG.tile h
      have hc := ih (it + 1) G it (by omega) (by omega) hG.lt (by have := hG.lo; omega)
      rw [show 5 + 12 * (8 * (it + 1)) = 5 + 12 * (8 * it) + 96 by omega] at hc
      exact by
        by_cases hE : ln t = W
        · exact w3_tile_e h hE (ite_eq_left hE.symm) hW hw rfl hb hG hT (by omega) hc
        · exact w3_tile_n h hE (ite_eq_right (Ne.symm hE)) hW hw rfl hb hG hT (by omega) hc
    obtain ⟨n, c⟩ := w3_search (w := 4) h rfl hI hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w3_head h rfl hI hb hG (.sel kp c)⟩

theorem w3_tiles5 (h : Setup k d) {W : Nat} {w : Nat} (hw5 : 4 < w ∧ w < 8) (hw : t.2.val / 32 = w) (hend : Gone k d t 1727 (5 + 11 * (8 * its k t.1)) 4 [(14, w), (17, w - 4)] F) :
    ∀ f it G I, it + f = its k t.1 → (I + 1) % 4294967296 = it → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 1249 (5 + 11 * (8 * it)) 4 (b3_1249 t G I w) (steps (step3 k t.1 w (ln t = W)) (8 * f) (8 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G I hf hI hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w3_search (w := w) (F := F) h rfl hI hb (m := 5 + 11 * (8 * it)) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega))
      (fun _ => by rw [show it = its k t.1 from hf]; exact hend) (31 - G) G (by omega) hp
    exact ⟨_, w3_head h rfl hI hb hG (.sel kp c)⟩
  | succ f ih =>
    intro it G I hf hI hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 1309 (5 + 11 * (8 * it)) 4 (b3_1309 t G it (t.1.val + 148 * it) w) (steps (step3 k t.1 w (ln t = W)) (8 * (f + 1)) (8 * it) ++ F) := fun G hG => by
      have e : steps (step3 k t.1 w (ln t = W)) (8 * (f + 1)) (8 * it) = steps (step3 k t.1 w (ln t = W)) 8 (8 * it) ++ steps (step3 k t.1 w (ln t = W)) (8 * f) (8 * (it + 1)) := by
        rw [show 8 * (f + 1) = 8 + 8 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      obtain ⟨μ, ρ, ω, X, Y, hT⟩ := hG.tile h
      have hc := ih (it + 1) G it (by omega) (by omega) hG.lt (by have := hG.lo; omega)
      rw [show 5 + 11 * (8 * (it + 1)) = 5 + 11 * (8 * it) + 88 by omega] at hc
      exact w3_tile_o h hw5 hw rfl hb hG hT (by omega) hc
    obtain ⟨n, c⟩ := w3_search (w := w) h rfl hI hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w3_head h rfl hI hb hG (.sel kp c)⟩

theorem follow4 (h : Setup k d) {W : Nat} (hw : t.2.val / 32 = 4) (hW : W = Elected k t.1 (wp t)) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 4 (ln t = W)) := by
  have he : prog k t.1 4 (ln t = W) = start t.1 4 (ln t = W) ++ ⟨0, 60, 5, .ptr⟩ :: (steps (step3 k t.1 4 (ln t = W)) (8 * its k t.1) (8 * 0) ++ [⟨1, 64 * (8 * its k t.1), 5 + 12 * (8 * its k t.1), .waitRead 0⟩] ++ fin 4 (5 + 12 * (8 * its k t.1))) := rfl
  rw [he, List.append_assoc]
  obtain ⟨n, c⟩ := finish (t := t) (m := 5 + 12 * (8 * its k t.1)) h (w := 4) (by omega)
  obtain ⟨n, c⟩ := w3_tiles4 h hW hw ⟨_, w3_drain4 h (q := 64 * (8 * its k t.1)) c⟩ (its k t.1) 0 0 4294967295 (Nat.zero_add _) (by decide) (by decide) (Nat.zero_le _)
  exact ⟨_, s4 h (by omega) hw <| .sel kp <| w3_enter h (by omega) (.sel kp c)⟩

theorem follow5 (h : Setup k d) {W : Nat} {w : Nat} (hw5 : 4 < w ∧ w < 8) (hw : t.2.val / 32 = w) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 w (ln t = W)) := by
  have he : prog k t.1 w (ln t = W) = start t.1 w (ln t = W) ++ ⟨0, 60, 5, .ptr⟩ :: (steps (step3 k t.1 w (ln t = W)) (8 * its k t.1) (8 * 0) ++ fin w (5 + 11 * (8 * its k t.1))) := by
    simp only [prog, main, show w ≠ 0 by omega, show w ≠ 1 by omega, show w ≠ 2 by omega, show w ≠ 3 by omega, show w ≠ 4 by omega, ↓reduceIte, List.append_nil]
  rw [he]
  obtain ⟨n, c⟩ := finish (t := t) (m := 5 + 11 * (8 * its k t.1)) h (w := w) (by omega)
  obtain ⟨n, c⟩ := w3_tiles5 h hw5 hw ⟨_, w3_drain5 h hw5 c⟩ (its k t.1) 0 0 4294967295 (Nat.zero_add _) (by decide) (by decide) (Nat.zero_le _)
  exact ⟨_, s4 h (by omega) hw <| .sel kp <| w3_enter h (by omega) (.sel kp c)⟩

theorem follow3 (h : Setup k d) {W : Nat} (hw : t.2.val / 32 = 3) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 3 (ln t = W)) := by
  have he : prog k t.1 3 (ln t = W) = start t.1 3 (ln t = W) ++ fin 3 5 := rfl
  rw [he]
  obtain ⟨n, c⟩ := finish (t := t) (m := 5) h (w := 3) (by decide)
  exact ⟨_, s3 h hw (.sel kp c)⟩

/-- **Every thread makes the records of its plan**, as long as what it hears is right. -/
theorem follows (h : Setup k d) (t : Thread k) : ∃ n, Sim k d t n (env k d t).start (plan t) := by
  unfold plan
  generalize hW : Elected k t.1 (wp t) = W
  replace hW := hW.symm
  have key : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 (wp t) (ln t = W)) := by
    have h1 := t.2.isLt; have h2 := h.nthreads; have h3 : wp t = t.2.val / 32 := rfl
    rcases (show wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 ∨ wp t = 4 ∨ 4 < wp t ∧ wp t < 8 by omega) with hw | hw | hw | hw | hw | hw
    · rw [hw]; exact follow0 h hw hW
    · rw [hw]; exact follow1 h hw hW
    · rw [hw]; exact follow2 h hw
    · rw [hw]; exact follow3 h hw
    · rw [hw]; exact follow4 h hw hW
    · exact follow5 h hw rfl
  obtain ⟨n, c⟩ := key
  exact ⟨n, c _ (starts h)⟩
end
#print axioms follows
end Lachesis.MoeGemmSecond
