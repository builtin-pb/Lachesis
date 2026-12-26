import Kernels.MoeGemmSecond.Follow0
import Kernels.MoeGemmSecond.Walk2

/-! # The warp that turns the scales runs as its trace says -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry} {W : Nat}

theorem w2_search (h : Setup k d) {m i it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 875 m 4 (b2_875 t G it) F) (hend : tiles k ≤ i → Gone k d t 1527 m 4 [(15, 2)] F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 861 m 4 (b2_861 t G it i) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, w2_found h hi hI hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, w2_end h hi hI hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := w2_search h hi hI hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, w2_next h hi hI hb (by omega) (by omega) (.sel kp c)⟩

theorem w2_tile (h : Setup k d) {G it m : Nat} (hm : m = 6 + 8 * it) (leave : Gone k d t 858 (6 + 8 * (it + 1)) 4 (b2_858 t G it) F) :
    Gone k d t 875 m 4 (b2_875 t G it) (steps (step2 t.1) 16 (16 * it) ++ F) := by
  obtain ⟨n, c⟩ := leave
  rw [show 6 + 8 * (it + 1) = m + 8 by omega] at c
  rw [show steps (step2 t.1) 16 (16 * it) = steps (step2 t.1) (8 + 8) (16 * it) from rfl, steps8, steps8]
  simp only [List.append_assoc, List.nil_append, steps]
  exact ⟨_, .sel kp <| w2_quarter0 h (by omega) <| .sel kp <| w2_quarter1 h (by omega) <| .sel kp <| w2_quarter2 h (by omega) <| .sel kp <| w2_quarter3 h (by omega) <| .sel kp <| w2_leave h (.sel kp c)⟩

theorem w2_tiles (h : Setup k d) (hend : Gone k d t 1527 (6 + 8 * its k t.1) 4 [(15, 2)] F) :
    ∀ f it G I, it + f = its k t.1 → (I + 1) % 4294967296 = it → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 858 (6 + 8 * it) 4 (b2_858 t G I) (steps (step2 t.1) (16 * f) (16 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G I hf hI hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w2_search (F := F) h rfl hI hb (m := 6 + 8 * it) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega)) (fun _ => by rw [show it = its k t.1 from hf]; exact hend) (31 - G) G (by omega) hp
    exact ⟨_, w2_head h rfl hI hb hG (.sel kp c)⟩
  | succ f ih =>
    intro it G I hf hI hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 875 (6 + 8 * it) 4 (b2_875 t G it) (steps (step2 t.1) (16 * (f + 1)) (16 * it) ++ F) := fun G hG => by
      have e : steps (step2 t.1) (16 * (f + 1)) (16 * it) = steps (step2 t.1) 16 (16 * it) ++ steps (step2 t.1) (16 * f) (16 * (it + 1)) := by
        rw [show 16 * (f + 1) = 16 + 16 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      exact w2_tile h rfl (ih (it + 1) G it (by omega) (by omega) hG.lt (by have := hG.lo; omega))
    obtain ⟨n, c⟩ := w2_search h rfl hI hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w2_head h rfl hI hb hG (.sel kp c)⟩

theorem follow2 (h : Setup k d) (hw : t.2.val / 32 = 2) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 2 (ln t = W)) := by
  have he : prog k t.1 2 (ln t = W) = start 2 (ln t = W) ++ (steps (step2 t.1) (16 * its k t.1) (16 * 0) ++ fin 2 (6 + 8 * its k t.1)) := rfl
  rw [he]
  obtain ⟨n, c⟩ := w2_tiles h (finish (t := t) h (w := 2) (by decide)) (its k t.1) 0 0 4294967295 (Nat.zero_add _) (by decide) (by decide) (Nat.zero_le _)
  exact ⟨_, s2 h hw (.sel kp c)⟩
end
end Lachesis.MoeGemmSecond
