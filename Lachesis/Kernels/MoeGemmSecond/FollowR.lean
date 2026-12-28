import Kernels.MoeGemmSecond.Follow0
import Kernels.MoeGemmSecond.WalkR

/-! # The elected peer lane relays each FULL completion -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry} {W : Nat}

theorem wR_search (h : Setup k d) {i it P : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 1149 7 4 (bR_1149 t G it P) F) (hend : tiles k ≤ i → Gone k d t 1730 7 4 [(14, 1)] F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 1102 7 4 (bR_1102 t G it i P) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, wR_found h hi hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, wR_end h hi hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := wR_search h hi hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, wR_next h hi hb (by omega) (by omega) (.sel kp c)⟩

theorem wR_tile (h : Setup k d) {G it : Nat} (hit : it < 2 ^ 24) (hG : G < 32) (leave : ∀ P, P = 2 * (it + 1) % 2 → Gone k d t 1101 7 4 (bR_1101 t G (it + 1) P) F) :
    ∀ f a P, a + f = 1 → P = (2 * it + a) % 2 → Gone k d t 1150 7 4 (bR_1150 t G it P a) (steps (stepR t.1) (8 * f + 8) (16 * it + 8 * a) ++ F)
  | f, a, P, hf, hP => by
    rw [steps8]; simp only [List.append_assoc]
    have key : Gone k d t 1206 7 4 (bR_1206 t G it P a) (steps (stepR t.1) (8 * f) (16 * it + 8 * a + 8) ++ F) := by
      by_cases h6 : a = 1
      · obtain rfl : f = 0 := by omega
        obtain ⟨n, c⟩ := leave (1 - P) (by omega)
        exact ⟨_, .sel kp <| wR_leave h (v := 8 * a + 8) (by omega) hit (.sel kp c)⟩
      · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨n, c⟩ := wR_tile h hit hG leave f (a + 1) (1 - P) (by omega) (by omega)
        exact ⟨_, .sel kp <| wR_again h (v := 8 * a + 8) (by omega) (.sel kp c)⟩
    obtain ⟨n, c⟩ := key
    exact ⟨_, .sel kp <| wR_loop0 h (by omega) hP <| .sel kp <| wR_again h (v := 8 * a + 4) (by omega) <| .sel kp <| wR_loop4 h (by omega) hP <| .sel kp c⟩

theorem wR_tiles (h : Setup k d) (hend : Gone k d t 1730 7 4 [(14, 1)] F) :
    ∀ f it G P, it + f = its k t.1 → P = 2 * it % 2 → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 1101 7 4 (bR_1101 t G it P) (steps (stepR t.1) (16 * f) (16 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G P hf hP hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := wR_search (F := F) h rfl hb (P := P) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega)) (fun _ => hend) (31 - G) G (by omega) hp
    exact ⟨_, wR_head h rfl hb (.sel kp c)⟩
  | succ f ih =>
    intro it G P hf hP hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 1149 7 4 (bR_1149 t G it P) (steps (stepR t.1) (16 * (f + 1)) (16 * it) ++ F) := fun G hG => by
      have e : steps (stepR t.1) (16 * (f + 1)) (16 * it) = steps (stepR t.1) (8 * 1 + 8) (16 * it + 8 * 0) ++ steps (stepR t.1) (16 * f) (16 * (it + 1)) := by
        rw [show 16 * (f + 1) = (8 * 1 + 8) + 16 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      obtain ⟨n, c⟩ := wR_tile h (F := steps (stepR t.1) (16 * f) (16 * (it + 1)) ++ F) (by omega) hG.lt (fun P hP => ih (it + 1) G P (by omega) hP hG.lt (by have := hG.lo; omega)) 1 0 P rfl (by omega)
      exact ⟨_, wR_place h (.sel kp c)⟩
    obtain ⟨n, c⟩ := wR_search h rfl hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| wR_head h rfl hb (.sel kp c)⟩

theorem followR (h : Setup k d) (hW : W = Elected k t.1 (wp t)) :
    Gone k d t 499 6 4 ((5, k.arg 1) :: (11, 1) :: (14, 1) :: (16, ln t) :: (17, 4294967293) :: (3, t.1) :: (10, 2621440) :: cnts k)
      (⟨0, 52, 6, .elect 1088⟩ :: (only (ln t = W) (steps (stepR t.1) (16 * its k t.1) 0) ++ fin 1 7)) := by
  have hend := finish (t := t) (m := 7) h (w := 1) (by decide)
  by_cases hE : ln t = W
  · rw [only, ite_eq_left hE]
    obtain ⟨n, c⟩ := wR_tiles h hend (its k t.1) 0 0 0 (Nat.zero_add _) rfl (by decide) (Nat.zero_le _)
    exact ⟨_, wR_enter h (ite_eq_left hE.symm) hW (.sel kp c)⟩
  · rw [only, ite_eq_right hE, List.nil_append]
    obtain ⟨n, c⟩ := hend
    exact ⟨_, wR_skip h (ite_eq_right (Ne.symm hE)) hW c⟩

end
end Lachesis.MoeGemmSecond
