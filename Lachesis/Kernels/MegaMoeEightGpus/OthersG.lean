import Kernels.MegaMoeEightGpus.OthersF
import Kernels.MegaMoeEightGpus.Told9
import Kernels.MegaMoeEightGpus.HaltR

/-! # Barrier 0's first two meetings end

What a rank's threads wait for before they have announced their counts is of their own launch: so no lane of the first part halts before line 441. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread}

theorem tog0 : together 319 = true ∧ (line 319).2.mask.isSome ∧ together 440 = true ∧ (line 440).2.mask.isSome := by decide +kernel
/-- How many of its block's meetings a lane of the first part has been through, up to the pulls. -/
theorem lap0_tab : tabX 255 [] [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 441, 1), (441, 531, 2)] (bw 0) = true := by decide +kernel

namespace World
theorem lapX {b : Nat} {l : List (Nat × Nat × Int)} {m x : Nat} {X : List (Nat × Nat)} (h : tabX m X l (bw b) = true) (hb : (barLs b).Nodup) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) (hi : i < (W.runs t).length) (hp : W.Past t i) (ha : tab l (W.pc t i) = some (x : Int)) (hl : W.pc t i < 6503 := by omega) : cntL (barLs b) (W.st t) i = x := by
  have h1 := potX_at (tabX_all h) hm hX hi.le hp hl ha
  have h2 := lap_weigh hb (st := W.st t) i
  have : (cntL (barLs b) (W.st t) i : Int) = x := h2.trans h1
  omega

/-- A branch that is never taken, or always. -/
theorem shun_br {p q r : Nat} {c : Term} (hl : line p = (some (r, true), .bra q)) (hc : look (bankAt p) r = some c) (H : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → c.eval (W.ρ t i) = 0) (hq : q ≠ p + 1) : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → W.pc t (i + 1) = q → False := fun i h1 h2 h3 h4 =>
  (took_br h1 h3 hl hc).1 (by omega) (H i h1 h2 h3)
theorem shun_on {p q r : Nat} {c : Term} (hl : line p = (some (r, true), .bra q)) (hc : look (bankAt p) r = some c) (H : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → c.eval (W.ρ t i) ≠ 0) (hq : q ≠ p + 1) : ∀ i < (W.runs t).length, W.Past t i → W.pc t i = p → W.pc t (i + 1) = p + 1 → False := fun i h1 h2 h3 h4 =>
  H i h1 h2 h3 ((took_br h1 h3 hl hc).2 (by omega))

theorem mask_low (hw : wp t < 4) : (255 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t
  exact (by decide : ∀ j < 8, (255 : Nat).testBit j = true) _ (by omega)
/-- Who stands at a barrier's line is of one of its warps. -/
theorem bar_warp {b : Fin 16} (hs : W.Stands t i) (hb : ∀ w < 16, barOf (W.pc t i) w = b) (hb' : barI (line (W.pc t i)).2 = true) : wp t ∈ barW b := by
  obtain ⟨b', h2, -, h4, -⟩ := bar_line hs.lt hs.past hb'
  rw [hb _ (W.wp_lt t)] at h2; rwa [h2] at h4
theorem in0 : wp t ∈ barW (0 : Fin 16) ↔ wp t < 4 := by
  change wp t ∈ [0, 1, 2, 3] ↔ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem lap0 {m : Nat} (hw : wp t < 4) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : tab [(0, 126, 0), (127, 142, 0), (143, 283, 0), (284, 320, 0), (320, 441, 1), (441, 531, 2)] (W.pc t i) = some (m : Int)) (hl : W.pc t i < 6503 := by omega) : cntL (barLs 0) (W.st t) i = m :=
  lapX lap0_tab (by decide) (mask_low hw) shuns_nil hi hp h hl

variable (S : W.Stopped)
include S

theorem not_open (h : W.pc t i ∈ [119, 146, 278]) : ¬W.Rests t i := fun hr => by
  have := stand_open S (.inl hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega

/-- Warps 0 to 3 come to barrier 0, and pass it. -/
theorem come_280 (hw : wp t < 4) : W.Comes t 319 0 :=
  all_come S (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog0.1 tog0.2.1 (fun {t i} hw hs => stand_ahead a280 (mask_low hw) shuns_nil hs fun hr h => not_open S (by simpa using h) hr) (by decide) t hw
theorem no_280 (hpc : W.pc t i = 319) : ¬W.Rests t i := fun h => by
  have hw := in0.1 (bar_warp (b := 0) (.inl h) (by rw [hpc]; decide) (by rw [hpc]; decide +kernel))
  refine no_bar S (b := 0) (m := 0) (fun u hu hw => ?_) h (by rw [hpc]; decide) (in0.2 hw) (lap0 hw (Stands.lt (.inl h)) (Stands.past (.inl h)) (by rw [hpc]; rfl))
  obtain ⟨i', h1, h2, h3, -, h5⟩ := come_280 S (in0.1 hw)
  exact ⟨i', h1, h2, by rw [h3]; decide, lap0 (in0.1 hw) h1 h2 (by rw [h3]; rfl), h5⟩
theorem come_310 (hw : wp t < 4) : W.Comes t 440 0 :=
  all_come S (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog0.2.2.1 tog0.2.2.2 (fun {t i} hw hs => stand_ahead a310 (mask_low hw) shuns_nil hs fun hr h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact not_open S (by simp [h]) hr
    · exact not_open S (by simp [h]) hr
    · exact not_open S (by simp [h]) hr
    · exact no_280 S h hr) (by decide) t hw
theorem no_310 (hpc : W.pc t i = 440) : ¬W.Rests t i := fun h => by
  have hw := in0.1 (bar_warp (b := 0) (.inl h) (by rw [hpc]; decide) (by rw [hpc]; decide +kernel))
  refine no_bar S (b := 0) (m := 1) (fun u hu hw => ?_) h (by rw [hpc]; decide) (in0.2 hw) (lap0 hw (Stands.lt (.inl h)) (Stands.past (.inl h)) (by rw [hpc]; rfl))
  obtain ⟨i', h1, h2, h3, -, h5⟩ := come_310 S (in0.1 hw)
  exact ⟨i', h1, h2, by rw [h3]; decide, lap0 (in0.1 hw) h1 h2 (by rw [h3]; rfl), h5⟩
end World
end Lachesis.MegaMoeEightGpus
