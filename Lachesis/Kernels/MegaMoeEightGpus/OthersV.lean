import Kernels.MegaMoeEightGpus.OthersU
import Kernels.MegaMoeEightGpus.FarewellFirst

/-! # The first warps' waits after the pulls -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

theorem togV : ∀ p ∈ [851, 1044, 1054, 1076, 1086], together p = true ∧ (line p).2.mask.isSome := by decide +kernel
theorem barV : ∀ p ∈ [851, 1044, 1054, 1076, 1086], p ∈ barLs 0 ∧ p ≠ 6486 ∧ (∀ w < 16, barOf p w = 0) ∧ barI (line p).2 = true := by decide +kernel

namespace World
/-- **Nobody halts at a line of barrier 0** to which the first warps of its block come for one phase. -/
theorem no_day_bar (S : W.Stuck) {p : Nat} {x : Nat → Nat} (hp5 : p ∈ [851, 1044, 1054, 1076, 1086]) (hpc : W.pc t i = p) (H : ∀ u : Thread k, u.1 = t.1 → wp u < 4 → W.Comes u p 0) (lap : ∀ {u : Thread k} {i : Nat}, u.1 = t.1 → wp u < 4 → i < (W.runs u).length → W.Past u i → W.pc u i = p → cntL (barLs 0) (W.st u) i = n) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  obtain ⟨b1, b2, b3, b4⟩ := barV p hp5
  have hw : wp t ∈ barW (0 : Fin 16) := bar_warp (b := 0) hs (by rw [hpc]; exact b3) (by rw [hpc]; exact b4)
  refine no_bar S.toStopped (b := 0) (m := n) (fun u hu hw' => ?_) h (by rw [hpc]; exact b1) hw (lap rfl (in0.1 hw) hs.lt hs.past hpc)
  obtain ⟨i', h1, h2, h3, -, h5⟩ := H u hu (in0.1 hw')
  exact ⟨i', h1, h2, by rw [h3]; exact b1, lap hu (in0.1 hw') h1 h2 h3, h5⟩

variable (S : W.Stuck) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem not_pull (h : W.pc t i ∈ 119 :: 146 :: 278 :: [319, 440, 491, 512, 530, 588, 623, 658, 753, 784]) : ¬W.Rests t i := fun hr => by
  by_cases h5 : W.pc t i = 784
  · exact no_577 S T (.inl h5) hr
  · exact no_early S (by simp only [List.mem_cons] at h ⊢; tauto) hr

theorem come_867 (hw : wp t < 4) (hc : 1 ≤ t.1.val ∧ t.1.val ≤ 48) : W.Comes t 851 0 :=
  all_come S.toStopped (P := fun t => wp t < 4 ∧ 1 ≤ t.1.val ∧ t.1.val ≤ 48) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 851 (by simp)).1 (togV 851 (by simp)).2 (fun {t i} hw hs => stand_ahead a867 (mask_low hw.1) (ways1 hw.2) hs fun hr h => not_pull S T h hr) (by decide) t ⟨hw, hc⟩
theorem no_867 (hpc : W.pc t i = 851) : ¬W.Rests t i := fun h => by
  have hc := at851 (Stands.lt (.inl h)) (by omega)
  refine no_day_bar S (n := 2) (x := id) (by simp) hpc (fun u hu hw => come_867 S T hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => ?_) h
  exact lapX (b := 0) t0.2.1 (by decide) (mask_low hw) (ways1 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)

end World
end Lachesis.MegaMoeEightGpus
