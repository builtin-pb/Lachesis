import Kernels.MoeGemmSecond.Follow0
import Kernels.MoeGemmSecond.Walk1
import Kernels.MoeGemmSecond.Walk1a
import Kernels.MoeGemmSecond.Walk1b
import Kernels.MoeGemmSecond.Walk1c
import Kernels.MoeGemmSecond.Walk1d

/-! # The warp that multiplies runs as its trace says -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry}

theorem w1_oct_e (h : Setup k d) {G it a P m W : Nat} {e : Prop} [Decidable e] (hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a) + it)
    (next : a < 1 → Gone k d t 529 (m + 64) 4 (b1_529 t G it (1 - P) (a + 1)) F) (leave : a = 1 → Gone k d t 485 (m + 65) 4 (b1_485 t G it (1 - P)) F) :
    Gone k d t 529 m 4 (b1_529 t G it P a) (step1b e (16 * it + 8 * a + 0) ++ (step1b e (16 * it + 8 * a + 1) ++ (step1b e (16 * it + 8 * a + 2) ++ (step1b e (16 * it + 8 * a + 3) ++
      (step1b e (16 * it + 8 * a + 4) ++ (step1b e (16 * it + 8 * a + 5) ++ (step1b e (16 * it + 8 * a + 6) ++ (step1b e (16 * it + 8 * a + 7) ++ F)))))))) := by
  by_cases h6 : a = 1
  · obtain ⟨n, c⟩ := leave h6
    have key := Go.sel (b := b1_835 t G it P a) kp <| w1_leave h (v := 8 * a + 4) (by omega) (by omega) (.sel kp c)
    exact ⟨_, .sel kp <| w1_0e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_1e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7el h hr hE he hW h6 hP (by omega) <| .sel kp <| key⟩
  · obtain ⟨n, c⟩ := next (by omega)
    have key := Go.sel (b := b1_835 t G it P a) kp <| w1_again7 h (v := 8 * a + 4) (by omega) (by omega) (.sel kp c)
    by_cases h0 : a = 0
    · exact ⟨_, .sel kp <| w1_0ef h hr hE he hW h0 hP (by omega) <| .sel kp <| w1_1e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| key⟩
    · exact ⟨_, .sel kp <| w1_0e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_1e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7e h hr hE he hW (by omega) hP (by omega) <| .sel kp <| key⟩

theorem w1_oct_n (h : Setup k d) {G it a P m W : Nat} {e : Prop} [Decidable e] (hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a) + it)
    (next : a < 1 → Gone k d t 529 (m + 64) 4 (b1_529 t G it (1 - P) (a + 1)) F) (leave : a = 1 → Gone k d t 485 (m + 65) 4 (b1_485 t G it (1 - P)) F) :
    Gone k d t 529 m 4 (b1_529 t G it P a) (step1b e (16 * it + 8 * a + 0) ++ (step1b e (16 * it + 8 * a + 1) ++ (step1b e (16 * it + 8 * a + 2) ++ (step1b e (16 * it + 8 * a + 3) ++
      (step1b e (16 * it + 8 * a + 4) ++ (step1b e (16 * it + 8 * a + 5) ++ (step1b e (16 * it + 8 * a + 6) ++ (step1b e (16 * it + 8 * a + 7) ++ F)))))))) := by
  by_cases h6 : a = 1
  · obtain ⟨n, c⟩ := leave h6
    have key := Go.sel (b := b1_835 t G it P a) kp <| w1_leave h (v := 8 * a + 4) (by omega) (by omega) (.sel kp c)
    exact ⟨_, .sel kp <| w1_0n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_1n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7nl h hE he hW h6 hP (by omega) <| .sel kp <| key⟩
  · obtain ⟨n, c⟩ := next (by omega)
    have key := Go.sel (b := b1_835 t G it P a) kp <| w1_again7 h (v := 8 * a + 4) (by omega) (by omega) (.sel kp c)
    by_cases h0 : a = 0
    · exact ⟨_, .sel kp <| w1_0nf h hE he hW h0 hP (by omega) <| .sel kp <| w1_1n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7n h hE he hW (by omega) hP (by omega) <| .sel kp <| key⟩
    · exact ⟨_, .sel kp <| w1_0n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_1n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_2n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_3n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_again3 h (v := 8 * a) (by omega) (by omega) <| .sel kp <| w1_4n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_5n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_6n h hE he hW (by omega) hP (by omega) <| .sel kp <| w1_7n h hE he hW (by omega) hP (by omega) <| .sel kp <| key⟩

theorem w1_oct (h : Setup k d) {G it a P m W : Nat} (hr : t.1.val % 2 = 0) (hW : W = Elected k t.1 (wp t)) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * (16 * it + 8 * a) + it)
    (next : a < 1 → Gone k d t 529 (m + 64) 4 (b1_529 t G it (1 - P) (a + 1)) F) (leave : a = 1 → Gone k d t 485 (m + 65) 4 (b1_485 t G it (1 - P)) F) :
    Gone k d t 529 m 4 (b1_529 t G it P a) (step1b (ln t = W) (16 * it + 8 * a + 0) ++ (step1b (ln t = W) (16 * it + 8 * a + 1) ++ (step1b (ln t = W) (16 * it + 8 * a + 2) ++ (step1b (ln t = W) (16 * it + 8 * a + 3) ++
      (step1b (ln t = W) (16 * it + 8 * a + 4) ++ (step1b (ln t = W) (16 * it + 8 * a + 5) ++ (step1b (ln t = W) (16 * it + 8 * a + 6) ++ (step1b (ln t = W) (16 * it + 8 * a + 7) ++ F)))))))) := by
  by_cases hE : ln t = W
  · exact w1_oct_e h hr hE (ite_eq_left hE.symm) hW ha hP hm next leave
  · exact w1_oct_n h hE (ite_eq_right (Ne.symm hE)) hW ha hP hm next leave

/-- A step that begins no tile. -/
theorem step1_mid {e : Prop} [Decidable e] {g : Nat} (hg : g % 16 ≠ 0) : step1 e g = step1b e g := by unfold step1; simp only [hg, ↓reduceIte, List.nil_append]

theorem w1_tile (h : Setup k d) {G it W : Nat} (hr : t.1.val % 2 = 0) (hW : W = Elected k t.1 (wp t)) (leave : ∀ P, P = 2 * (it + 1) % 2 → Gone k d t 485 (6 + 129 * (it + 1)) 4 (b1_485 t G it P) F) :
    ∀ f a P m, a + f = 1 → P = (2 * it + a) % 2 → m = 6 + 8 * (16 * it + 8 * a) + it → Gone k d t 529 m 4 (b1_529 t G it P a) (steps (step1b (ln t = W)) (8 * f + 8) (16 * it + 8 * a) ++ F)
  | f, a, P, m, hf, hP, hm => by
    rw [steps8]; simp only [List.append_assoc]
    refine w1_oct h hr hW (by omega) hP hm (fun ha => ?_) fun ha => ?_
    · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      exact w1_tile h hr hW leave f (a + 1) (1 - P) (m + 64) (by omega) (by omega) (by omega)
    · obtain rfl : f = 0 := by omega
      rw [show m + 65 = 6 + 129 * (it + 1) by omega]
      exact leave _ (by omega)

theorem w1_search (h : Setup k d) {m i it I P : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 514 m 4 (b1_514 t G it P) F) (hend : tiles k ≤ i → Gone k d t 502 m 4 (b1_502 t I) F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 488 m 4 (b1_488 t G it i I P) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, w1_found h hi hI hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, w1_end h hi hI hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := w1_search h hi hI hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, w1_next h hi hI hb (by omega) (by omega) (.sel kp c)⟩

theorem steps_congr {f g : Nat → List Entry} : ∀ (n i : Nat), (∀ j, i ≤ j → j < i + n → f j = g j) → steps f n i = steps g n i
  | 0, _, _ => rfl
  | n + 1, i, h => by change f i ++ _ = g i ++ _; rw [h i (Nat.le_refl _) (by omega), steps_congr n (i + 1) fun j h1 h2 => h j (by omega) (by omega)]

theorem step1_tile (e : Prop) [Decidable e] (it : Nat) : steps (step1 e) 16 (16 * it) =
    ⟨1, 64 * (16 * it), 6 + 129 * it, .wait (temptyAt (it % 2)) (odd (it / 2)) .cluster⟩ :: ⟨1, 64 * (16 * it) + 1, 6 + 129 * it, .fence .tcAfter⟩ :: steps (step1b e) 16 (16 * it) := by
  change step1 e (16 * it) ++ steps (step1 e) 15 (16 * it + 1) = _ :: _ :: (step1b e (16 * it) ++ steps (step1b e) 15 (16 * it + 1))
  rw [steps_congr 15 (16 * it + 1) fun j h1 h2 => step1_mid (by omega)]
  unfold step1
  have h1 : 16 * it % 16 = 0 := by omega
  have h2 : 16 * it / 16 = it := by omega
  simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, show 6 + 8 * (16 * it) + it = 6 + 129 * it by omega]

theorem w1_tiles (h : Setup k d) {W : Nat} (hr : t.1.val % 2 = 0) (hW : W = Elected k t.1 (wp t)) (hend : ∀ I, (I + 1) % 4294967296 = its k t.1 → I < 4294967296 → Gone k d t 502 (6 + 129 * its k t.1) 4 (b1_502 t I) F) :
    ∀ f it G I P, it + f = its k t.1 → (I + 1) % 4294967296 = it → I < 4294967296 → P = 2 * it % 2 → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it →
      Gone k d t 485 (6 + 129 * it) 4 (b1_485 t G I P) (steps (step1 (ln t = W)) (16 * f) (16 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G I P hf hI hI' hP hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w1_search (F := F) h rfl hI hb (P := P) (m := 6 + 129 * it) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega))
      (fun _ => by rw [show it = its k t.1 from hf]; exact hend I (hI.trans hf) hI') (31 - G) G (by omega) hp
    exact ⟨_, w1_head h rfl hI hb hG (.sel kp c)⟩
  | succ f ih =>
    intro it G I P hf hI hI' hP hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 514 (6 + 129 * it) 4 (b1_514 t G it P) (steps (step1 (ln t = W)) (16 * (f + 1)) (16 * it) ++ F) := fun G hG => by
      have e : steps (step1 (ln t = W)) (16 * (f + 1)) (16 * it) = steps (step1 (ln t = W)) 16 (16 * it) ++ steps (step1 (ln t = W)) (16 * f) (16 * (it + 1)) := by
        rw [show 16 * (f + 1) = 16 + 16 * f by omega, steps_add]; rfl
      rw [e, step1_tile, List.append_assoc]
      obtain ⟨n, c⟩ := w1_tile h (F := steps (step1 (ln t = W)) (16 * f) (16 * (it + 1)) ++ F) hr hW (fun P hP => ih (it + 1) G it P (by omega) (by omega) (by omega) hP hG.lt (by have := hG.lo; omega)) 1 0 P (6 + 129 * it) rfl (by omega) (by omega)
      exact ⟨_, w1_open h (by omega) (.sel kp c)⟩
    obtain ⟨n, c⟩ := w1_search h rfl hI hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w1_head h rfl hI hb hG (.sel kp c)⟩

theorem follow1 (h : Setup k d) {W : Nat} (hw : t.2.val / 32 = 1) (hW : W = Elected k t.1 (wp t)) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 1 (ln t = W)) := by
  have he : prog k t.1 1 (ln t = W) = start 1 (ln t = W) ++ (if t.1.val % 2 = 0 then steps (step1 (ln t = W)) (16 * its k t.1) (16 * 0) ++
      (if its k t.1 = 0 then [] else [⟨1, 64 * (16 * its k t.1), 6 + 129 * its k t.1, .wait (temptyAt ((its k t.1 - 1) % 2)) (odd ((its k t.1 - 1) / 2 + 1)) .cluster⟩]) ++ fin 1 (6 + 129 * its k t.1) else fin 1 6) := rfl
  rw [he]
  have key : Gone k d t 463 6 4 [(5, (k.arg 1)), (11, (k.arg 0)), (12, t.1.val % 2), (15, 1), (17, ln t), (18, 4294967293), (3, t.1), (10, 2621440)] (if t.1.val % 2 = 0 then steps (step1 (ln t = W)) (16 * its k t.1) (16 * 0) ++
      (if its k t.1 = 0 then [] else [⟨1, 64 * (16 * its k t.1), 6 + 129 * its k t.1, .wait (temptyAt ((its k t.1 - 1) % 2)) (odd ((its k t.1 - 1) / 2 + 1)) .cluster⟩]) ++ fin 1 (6 + 129 * its k t.1) else fin 1 6) := by
    rcases Nat.mod_two_eq_zero_or_one t.1.val with hr | hr
    · rw [ite_eq_left hr, List.append_assoc]
      have hend : ∀ I, (I + 1) % 4294967296 = its k t.1 → I < 4294967296 → Gone k d t 502 (6 + 129 * its k t.1) 4 (b1_502 t I)
          ((if its k t.1 = 0 then [] else [⟨1, 64 * (16 * its k t.1), 6 + 129 * its k t.1, .wait (temptyAt ((its k t.1 - 1) % 2)) (odd ((its k t.1 - 1) / 2 + 1)) .cluster⟩]) ++ fin 1 (6 + 129 * its k t.1)) := fun I hI hI' => by
        obtain ⟨n, c⟩ := finish (t := t) (m := 6 + 129 * its k t.1) h (w := 1) (by decide)
        have hs := pre_small h (Nat.le_refl 32)
        have hn : its k t.1 < 2 ^ 24 := by unfold its tiles ld; omega
        by_cases h0 : its k t.1 = 0
        · rw [ite_eq_left h0]
          exact ⟨_, .sel kp <| w1_drain0 h (.sel kp c)⟩
        · rw [ite_eq_right h0, show its k t.1 - 1 = I by omega]
          exact ⟨_, .sel kp <| w1_drain1 h (by omega) (.sel kp c)⟩
      obtain ⟨n, c⟩ := w1_tiles h hr hW hend (its k t.1) 0 0 4294967295 0 (Nat.zero_add _) (by decide) (by decide) rfl (by decide) (Nat.zero_le _)
      exact ⟨_, .sel kp <| w1_enter h hr (.sel kp c)⟩
    · rw [ite_eq_right (by omega)]
      obtain ⟨n, c⟩ := finish (t := t) (m := 6) h (w := 1) (by decide)
      exact ⟨_, .sel kp <| w1_skip h (.sel kp c)⟩
  obtain ⟨n, c⟩ := key
  by_cases hE : ln t = W
  · exact ⟨_, s1e h hE (ite_eq_left hE.symm) hW hw (.sel kp c)⟩
  · exact ⟨_, s1n h hE (ite_eq_right (Ne.symm hE)) hW hw (.sel kp c)⟩
end
end Lachesis.MoeGemmSecond
