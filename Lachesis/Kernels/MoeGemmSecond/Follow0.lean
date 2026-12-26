import Kernels.MoeGemmSecond.States
import Kernels.MoeGemmSecond.Walk0a
import Kernels.MoeGemmSecond.Walk0b
import Kernels.MoeGemmSecond.WalkS

/-! # The warp that has the copies made runs as its trace says -/

namespace Lachesis.MoeGemmSecond
open Front Flow

/-- The registers of a state are among those known, their numbers written another way. -/
macro "kp" : term => `(by
  repeat (refine ⟨by first | exact rfl | exact (rfl : _ = some _).trans (congrArg some (by omega)), ?_⟩)
  trivial)

/-- The numbers of an iteration, whichever the block. -/
theorem its_lt {k : KLaunch} {c it : Nat} : it < its k c ↔ c + 148 * it < tiles k := by unfold its tiles ld; omega

theorem steps8 (st : Nat → List Entry) (n g : Nat) : steps st (n + 8) g = st (g + 0) ++ (st (g + 1) ++ (st (g + 2) ++ (st (g + 3) ++ (st (g + 4) ++ (st (g + 5) ++ (st (g + 6) ++ (st (g + 7) ++ steps st n (g + 8)))))))) := rfl
theorem steps_add (st : Nat → List Entry) (n : Nat) : ∀ (m g : Nat), steps st (m + n) g = steps st m g ++ steps st n (g + m)
  | 0, g => by rw [Nat.zero_add]; rfl
  | m + 1, g => by rw [Nat.add_right_comm]; change st g ++ steps st (m + n) (g + 1) = (st g ++ steps st m (g + 1)) ++ _; rw [steps_add st n m, List.append_assoc]; congr 3; omega

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {F : List Entry} {rk : Nat}

/-- `Go`, in as many steps as it takes. -/
abbrev Gone (k : KLaunch) (d : KDecoded) (t : Thread k) (pc m cl : Nat) (b : Regs) (F : List Entry) : Prop := ∃ n, Go k d t n pc m cl b F
theorem Gone.sel {pc m cl : Nat} {b b' : Regs} (h : Gone k d t pc m cl b' F) (hb : b'.foldr (fun z P => b.lookup z.1 = some z.2 ∧ P) True) : Gone k d t pc m cl b F := let ⟨n, h⟩ := h; ⟨n, .sel hb h⟩

theorem tile_small (h : Setup k d) {i : Nat} (hi : i < tiles k) : i < 2 ^ 30 := by have := pre_small h (Nat.le_refl 32); unfold tiles at hi; omega

theorem w0_search (h : Setup k d) {m i it I P : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30)
    (hfound : ∀ G, Here k i G → Gone k d t 186 m 4 (b0_186 t G it i P rk) F) (hend : tiles k ≤ i → Gone k d t 383 m 4 (b0_383 t P rk) F) :
    ∀ j G, G + j = 31 → 56 * pre k G ≤ i → Gone k d t 172 m 4 (b0_172 t G it i P rk) F
  | j, G, hj, hG => by
    by_cases hh : i < 56 * pre k (G + 1)
    · obtain ⟨n, c⟩ := hfound G ⟨by omega, hG, hh⟩
      exact ⟨_, w0_found h hi hI hb (by omega) hh (.sel kp c)⟩
    · match j, hj with
      | 0, hj =>
        obtain rfl : G = 31 := by omega
        have e : pre k (31 + 1) = pre k 32 := rfl
        obtain ⟨n, c⟩ := hend (by unfold tiles; omega)
        exact ⟨_, w0_end h hi hI hb (by omega) (.sel kp c)⟩
      | j + 1, hj =>
        obtain ⟨n, c⟩ := w0_search h hi hI hb hfound hend j (G + 1) (by omega) (by omega)
        exact ⟨_, w0_next h hi hI hb (by omega) (by omega) (.sel kp c)⟩

theorem w0_half (h : Setup k d) {G i it a P μ ρ ω X Y : Nat} (hr : t.1.val % 2 = rk) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it) (ha : a < 2) (hP : P = (2 * it + a) % 2)
    (next : a < 1 → Gone k d t 208 6 4 (b0_208 t G it (1 - P) rk μ ρ ω X Y (a + 1)) F) (leave : a = 1 → Gone k d t 164 6 4 (b0_164 t G it (1 - P) rk) F) :
    Gone k d t 208 6 4 (b0_208 t G it P rk μ ρ ω X Y a) (step0 k t.1 (16 * it + 8 * a + 0) ++ (step0 k t.1 (16 * it + 8 * a + 1) ++ (step0 k t.1 (16 * it + 8 * a + 2) ++ (step0 k t.1 (16 * it + 8 * a + 3) ++
      (step0 k t.1 (16 * it + 8 * a + 4) ++ (step0 k t.1 (16 * it + 8 * a + 5) ++ (step0 k t.1 (16 * it + 8 * a + 6) ++ (step0 k t.1 (16 * it + 8 * a + 7) ++ F)))))))) := by
  have key : ∃ n, Go k d t n 377 6 4 (b0_377 t G it P rk μ ρ ω X Y a) F := by
    by_cases h6 : a = 1
    · obtain ⟨n, c⟩ := leave h6
      exact ⟨_, .sel kp <| w0_leave h (v := 1024 * a + 1408) (by omega) (.sel kp c)⟩
    · obtain ⟨n, c⟩ := next (by omega)
      exact ⟨_, .sel kp <| w0_again h (v := 1024 * a + 1408) (by omega) (.sel kp c)⟩
  obtain ⟨n, c⟩ := key
  rcases (show rk = 0 ∨ rk = 1 by omega) with rfl | rfl
  · exact ⟨_, .sel kp <| w0_loop0_0 h hr ha hP hG hT hi <| .sel kp <| w0_again h (v := 1024 * a + 896) (by omega) <| .sel kp <| w0_loop4_0 h hr ha hP hG hT hi <| .sel kp c⟩
  · exact ⟨_, .sel kp <| w0_loop0_1 h hr ha hP hG hT hi <| .sel kp <| w0_again h (v := 1024 * a + 896) (by omega) <| .sel kp <| w0_loop4_1 h hr ha hP hG hT hi <| .sel kp c⟩

theorem w0_tile (h : Setup k d) {G i it μ ρ ω X Y : Nat} (hr : t.1.val % 2 = rk) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it) (leave : ∀ P, P = 2 * (it + 1) % 2 → Gone k d t 164 6 4 (b0_164 t G it P rk) F) :
    ∀ f a P, a + f = 1 → P = (2 * it + a) % 2 → Gone k d t 208 6 4 (b0_208 t G it P rk μ ρ ω X Y a) (steps (step0 k t.1) (8 * f + 8) (16 * it + 8 * a) ++ F)
  | f, a, P, hf, hP => by
    rw [steps8]; simp only [List.append_assoc]
    refine w0_half h hr hG hT hi (by omega) hP (fun ha => ?_) fun ha => ?_
    · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      exact w0_tile h hr hG hT hi leave f (a + 1) (1 - P) (by omega) (by omega)
    · obtain rfl : f = 0 := by omega
      exact leave _ (by omega)

/-- All tiles of the block, from the `it`-th on. -/
theorem w0_tiles (h : Setup k d) (hr : t.1.val % 2 = rk) (hend : ∀ P, P = 2 * its k t.1 % 2 → Gone k d t 383 6 4 (b0_383 t P rk) F) :
    ∀ f it G I P, it + f = its k t.1 → (I + 1) % 4294967296 = it → P = 2 * it % 2 → G < 32 → 56 * pre k G ≤ t.1.val + 148 * it → Gone k d t 164 6 4 (b0_164 t G I P rk) (steps (step0 k t.1) (16 * f) (16 * it) ++ F) := by
  intro f
  induction f with
  | zero =>
    intro it G I P hf hI hP hG hp
    have hi : tiles k ≤ t.1.val + 148 * it := by have := (its_lt (k := k) (c := t.1) (it := it)).not; omega
    have hc := t.1.isLt; have hn := h.nctas
    have hs := pre_small h (Nat.le_refl 32)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by unfold its tiles ld at hf; omega
    obtain ⟨n, c⟩ := w0_search (F := F) h rfl hI hb (P := P) (rk := rk) (fun G hG => absurd hG.hi (by have := pre_mono (k := k) (show G + 1 ≤ 32 from hG.lt); unfold tiles at hi; omega)) (fun _ => hend P (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, w0_head h rfl hI hb hG (.sel kp c)⟩
  | succ f ih =>
    intro it G I P hf hI hP hG hp
    have hi := (its_lt (k := k) (c := t.1) (it := it)).1 (by omega)
    have hb : t.1.val + 148 * it < 2 ^ 30 := by have := tile_small h hi; omega
    have hfound : ∀ G, Here k (t.1.val + 148 * it) G → Gone k d t 186 6 4 (b0_186 t G it (t.1.val + 148 * it) P rk) (steps (step0 k t.1) (16 * (f + 1)) (16 * it) ++ F) := fun G hG => by
      obtain ⟨μ, ρ, ω, X, Y, hT⟩ := hG.tile h
      have e : steps (step0 k t.1) (16 * (f + 1)) (16 * it) = steps (step0 k t.1) (8 * 1 + 8) (16 * it + 8 * 0) ++ steps (step0 k t.1) (16 * f) (16 * (it + 1)) := by
        rw [show 16 * (f + 1) = (8 * 1 + 8) + 16 * f by omega, steps_add]; rfl
      rw [e, List.append_assoc]
      obtain ⟨n, c⟩ := w0_tile h hr hG hT rfl (F := steps (step0 k t.1) (16 * f) (16 * (it + 1)) ++ F) (fun P hP => ih (it + 1) G it P (by omega) (by omega) hP hG.lt (by have := hG.lo; omega)) 1 0 P rfl (by omega)
      exact ⟨_, w0_place h hb hG hT (.sel kp c)⟩
    obtain ⟨n, c⟩ := w0_search h rfl hI hb hfound (fun e => absurd e (by omega)) (31 - G) G (by omega) hp
    exact ⟨_, .sel kp <| w0_head h rfl hI hb hG (.sel kp c)⟩

/-! ## The whole trace -/

theorem finish (h : Setup k d) {m w : Nat} (hw : w < 8) : Gone k d t 1527 m 4 [(15, w)] (fin w m) := by
  have e := List.append_nil (fin w m)
  rw [← e]
  rcases Nat.eq_zero_or_pos w with rfl | h0
  · exact ⟨_, end0 (n := 2) h (Go.exit h rfl rfl)⟩
  · exact ⟨_, end1 (n := 2) h ⟨h0, hw⟩ (Go.exit h rfl rfl)⟩

theorem starts (h : Setup k d) : At (env k d t).start 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] := by
  refine ⟨rfl, rfl, fun r v hr => ?_, rfl⟩
  rw [h.initial t]
  match r with
  | 0 | 1 | 2 | 3 => exact hr
  | r + 4 => cases hr

theorem follow0 (h : Setup k d) {W : Nat} (hw : t.2.val / 32 = 0) (hW : W = Elected k t.1 (wp t)) : Gone k d t 0 0 0 [(0, t.1.val % 2), (1, t.2.val), (2, ln t), (3, t.1)] (prog k t.1 0 (ln t = W)) := by
  have he : prog k t.1 0 (ln t = W) = start 0 (ln t = W) ++ ⟨0, 52, 5, .elect 137⟩ ::
      (only (ln t = W) (steps (step0 k t.1) (16 * its k t.1) (16 * 0) ++ if t.1.val % 2 = 1 then (List.range 8).map (fun i => ⟨1, 64 * (16 * its k t.1 + i), 6, .wait (emptyAt i) (odd (2 * its k t.1)) .cta⟩) else []) ++ fin 0 6) := rfl
  rw [he]
  by_cases hE : ln t = W
  · have hd : ∀ P, P = 2 * its k t.1 % 2 → Gone k d t 383 6 4 (b0_383 t P (t.1.val % 2)) ((if t.1.val % 2 = 1 then (List.range 8).map (fun i => ⟨1, 64 * (16 * its k t.1 + i), 6, .wait (emptyAt i) (odd (2 * its k t.1)) .cta⟩) else []) ++ fin 0 6) := fun P hP => by
      obtain ⟨n, c⟩ := finish (t := t) (m := 6) h (w := 0) (by decide)
      rcases Nat.mod_two_eq_zero_or_one t.1.val with hr | hr <;> rw [hr]
      · exact ⟨_, .sel kp <| w0_drain0 h (N := 0) hP (.sel kp c)⟩
      · exact ⟨_, .sel kp <| w0_drain1 h hP (.sel kp c)⟩
    obtain ⟨n, c⟩ := w0_tiles h rfl hd (its k t.1) 0 0 4294967295 0 (Nat.zero_add _) (by decide) rfl (by decide) (Nat.zero_le _)
    rw [show ∀ X, only (ln t = W) X = X from fun X => ite_eq_left hE, List.append_assoc]
    exact ⟨_, s0e h hE (ite_eq_left hE.symm) hW hw (.sel kp c)⟩
  · obtain ⟨n, c⟩ := finish (t := t) (m := 6) h (w := 0) (by decide)
    rw [show ∀ X, only (ln t = W) X = [] from fun X => ite_eq_right hE, List.nil_append]
    exact ⟨_, s0n h hE (ite_eq_right (Ne.symm hE)) hW hw (.sel kp c)⟩
end
end Lachesis.MoeGemmSecond
