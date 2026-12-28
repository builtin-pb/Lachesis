import Kernels.MoeGemmSecond.Follow0
import Kernels.MoeGemmSecond.Walk2

/-! # The warp that turns the scales runs as its trace says -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry} {W : Nat}

theorem w2_search (h : Setup k d) {m i it P : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 986 m 4 (b2_986 t G it P) F) (hend : tiles k ≤ i → Gone k d t 1730 m 4 [(14, 2)] F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 939 m 4 (b2_939 t G it i P) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, w2_found h hi hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, w2_end h hi hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := w2_search h hi hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, w2_next h hi hb (by omega) (by omega) (.sel kp c)⟩

theorem w2_tile (h : Setup k d) {G it : Nat} (hit : it < 2 ^ 24) (hG : G < 32) (leave : ∀ P, P = 2 * (it + 1) % 2 → Gone k d t 938 (6 + 8 * (it + 1)) 4 (b2_938 t G (it + 1) P) F) :
    ∀ f a P m, a + f = 1 → P = (2 * it + a) % 2 → m = 6 + 2 * (4 * it + 2 * a) → Gone k d t 987 m 4 (b2_987 t G it P a) (steps (step2 t.1) (8 * f + 8) (16 * it + 8 * a) ++ F)
  | f, a, P, m, hf, hP, hm => by
    rw [steps8]; simp only [List.append_assoc]
    have key : Gone k d t 1082 (m + 4) 4 (b2_1082 t G it P a) (steps (step2 t.1) (8 * f) (16 * it + 8 * a + 8) ++ F) := by
      by_cases h6 : a = 1
      · obtain rfl : f = 0 := by omega
        obtain ⟨n, c⟩ := leave (1 - P) (by omega)
        rw [show 6 + 8 * (it + 1) = m + 4 by omega] at c
        exact ⟨_, .sel kp <| w2_leave h (v := 8 * a + 8) (by omega) hit (.sel kp c)⟩
      · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨n, c⟩ := w2_tile h hit hG leave f (a + 1) (1 - P) (m + 4) (by omega) (by omega) (by omega)
        exact ⟨_, .sel kp <| w2_again h (v := 8 * a + 8) (by omega) (.sel kp c)⟩
    obtain ⟨n, c⟩ := key
    exact ⟨_, .sel kp <| w2_loop0 h (by omega) hP hm <| .sel kp <| w2_again h (v := 8 * a + 4) (by omega) <| .sel kp <| w2_loop4 h (by omega) hP (by omega) <| .sel kp c⟩

theorem w2_tiles (h : Setup k d) (hend : Gone k d t 1730 (6 + 8 * its k t.1) 4 [(14, 2)] F) :
    ∀ f it G P, it + f = its k t.1 → P = 2 * it % 2 → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 938 (6 + 8 * it) 4 (b2_938 t G it P) (steps (step2 t.1) (16 * f) (16 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G P hf hP hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w2_search (F := F) h rfl hb (P := P) (m := 6 + 8 * it) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega)) (fun _ => by rw [show it = its k t.1 from hf]; exact hend) (31 - G) G (by omega) hp
    exact ⟨_, w2_head h rfl hb (.sel kp c)⟩
  | succ f ih =>
    intro it G P hf hP hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 986 (6 + 8 * it) 4 (b2_986 t G it P) (steps (step2 t.1) (16 * (f + 1)) (16 * it) ++ F) := fun G hG => by
      have e : steps (step2 t.1) (16 * (f + 1)) (16 * it) = steps (step2 t.1) (8 * 1 + 8) (16 * it + 8 * 0) ++ steps (step2 t.1) (16 * f) (16 * (it + 1)) := by
        rw [show 16 * (f + 1) = (8 * 1 + 8) + 16 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      obtain ⟨n, c⟩ := w2_tile h (F := steps (step2 t.1) (16 * f) (16 * (it + 1)) ++ F) (by omega) hG.lt (fun P hP => ih (it + 1) G P (by omega) hP hG.lt (by have := hG.lo; omega)) 1 0 P (6 + 8 * it) rfl (by omega) (by omega)
      exact ⟨_, w2_place h (.sel kp c)⟩
    obtain ⟨n, c⟩ := w2_search h rfl hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w2_head h rfl hb (.sel kp c)⟩

theorem follow2 (h : Setup k d) (hw : t.2.val / 32 = 2) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 2 (ln t = W)) := by
  have he : prog k t.1 2 (ln t = W) = start t.1 2 (ln t = W) ++ (steps (step2 t.1) (16 * its k t.1) (16 * 0) ++ fin 2 (6 + 8 * its k t.1)) := rfl
  rw [he]
  obtain ⟨n, c⟩ := w2_tiles h (finish (t := t) h (w := 2) (by decide)) (its k t.1) 0 0 0 (Nat.zero_add _) rfl (by decide) (Nat.zero_le _)
  exact ⟨_, s2 h hw (.sel kp c)⟩
end
end Lachesis.MoeGemmSecond
