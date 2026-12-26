import Kernels.MegaMoeEightGpus.LackB2

/-! # An epilogue's warp waits at a barrier: another of its block is not there yet -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- An epilogue's warp waits at a barrier: another of its block is not there yet. -/
theorem lack_bar (S : W.Stuck) {t : Thread k} {i : Nat} (h : W.Real t i) (hp : W.pc t i ∈ Epi.barsE) :
    ∃ u iu, W.Real u iu ∧ W.InLoop u iu ∧ 8 ≤ wp u ∧ ld u.1 = ld t.1 ∧ (rnd W u iu < rnd W t i ∨ rnd W u iu = rnd W t i ∧ W.pc u iu ≠ 3436 ∧ W.pc u iu < W.pc t i) := by
  classical
  by_contra hno
  have H : ∀ u iu, W.Real u iu → W.InLoop u iu → 8 ≤ wp u → ld u.1 = ld t.1 → ¬(rnd W u iu < rnd W t i ∨ rnd W u iu = rnd W t i ∧ W.pc u iu ≠ 3436 ∧ W.pc u iu < W.pc t i) := fun u iu h1 h1a h2 h3 h4 => hno ⟨u, iu, h1, h1a, h2, h3, h4⟩
  have hs : W.Stands t i := .inl h.2
  have hw : 8 ≤ wp t := epi_warp hs.lt hs.past (by have := Epi.bars_in _ hp; omega)
  have w1 : 8 ≤ wp t ∧ wp t < 16 := ⟨hw, W.wp_lt t⟩
  have all : ∀ {v iv}, v.1.val = t.1.val → 8 ≤ wp v → W.Stands v iv → _ := fun {v iv} h1 h2 h3 => Epi.all_ahead S h hp hw h1 h2 h3 H
  obtain ⟨-, -, -, -, o5, o6, -⟩ := Epi.bar_order
  have mates : ∀ {L : List Nat} {v u : Thread k}, Mate v u → v.1 = t.1 ∧ wp v ∈ L → u.1 = t.1 ∧ wp u ∈ L := fun h h' => ⟨h.1 ▸ h'.1, h.2 ▸ h'.2⟩
  have meets : (∀ K ∈ barLs 2, together K = true ∧ (line K).2.mask.isSome = true ∧ K ≠ 6486) ∧ ∀ K ∈ wgLs, together K = true ∧ (line K).2.mask.isSome = true ∧ K ≠ 6486 := by decide +kernel
  rcases o6 _ hp with hb | hb
  · -- a barrier of a half
    refine no_bar S.toStopped (b := Epi.wgb t) (m := cntL wgLs (W.st t) i) (fun u hu hwu => ?_) h.2 (by rw [Epi.wgb_ls]; exact hb) (Epi.wgb_in w1) (by rw [Epi.wgb_ls])
    rw [Epi.wgb_ls]
    refine Epi.all_comeL S.toStopped (P := fun v => v.1 = t.1 ∧ wp v ∈ barW (Epi.wgb t).val) mates (by decide) meets.2 (fun {v iv} hv hsv => ?_) u ⟨hu, hwu⟩
    obtain ⟨w2, hh⟩ := Epi.half_of w1 hv.2
    have hc : v.1.val = t.1.val := congrArg Fin.val hv.1
    rcases all hc w2.1 hsv with g | ⟨g1, g2, g3, g4⟩
    · have := Epi.no_ahead h.2 ((by decide : ∀ p ∈ wgLs, p ∉ barLs 2) _ hb) hc w1 w2 hsv.lt.le hsv.past; omega
    · exact Epi.half_ahead S.tot.toSums hs.lt hs.past hsv.lt hsv.past hc hw w2.1 hh hb g2 g3 g4 g1
  · -- the block's last barrier of the task
    refine no_bar S.toStopped (b := 2) (m := cntL (barLs 2) (W.st t) i) (fun u hu hwu => ?_) h.2 hb (Epi.late_two w1) rfl
    refine Epi.all_comeL S.toStopped (L := barLs 2) (P := fun v => v.1 = t.1 ∧ wp v ∈ barW 2) mates (by decide) meets.1 (fun {v iv} hv hsv => ?_) u ⟨hu, hwu⟩
    have hv8 : 8 ≤ wp v := by
      have := hv.2; change wp v ∈ [8, 9, 10, 11, 12, 13, 14, 15] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    rcases all (congrArg Fin.val hv.1) hv8 hsv with g | ⟨g1, g2, g3, g4⟩
    · exact .inl g
    · exact .inr ⟨by rw [← o5 _ hp _ g2 hb g3 g4]; exact hb, g1⟩
end World
end Lachesis.MegaMoeEightGpus
