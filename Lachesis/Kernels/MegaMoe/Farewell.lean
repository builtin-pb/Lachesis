import Kernels.MegaMoe.Farewell2
import Kernels.MegaMoe.Farewell6

/-! # The blocks' farewell to the tasks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem cntL1 {st : Nat → State} (i : Nat) : cntL (barLs 1) st i = cnt st 364 i + (cnt st 577 i + (cnt st 2758 i + (cnt st 5430 i + 0))) := by
  rw [← cntL_none i, ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide)]; rfl
theorem cntL9 {st : Nat → State} (i : Nat) : cntL (barLs 9) st i = cnt st 1919 i + (cnt st 2346 i + (cnt st 2729 i + (cnt st 5403 i + (cnt st 5922 i + 0)))) := by
  rw [← cntL_none i, ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide), ← cntL_head (by decide)]; rfl
theorem ep_1 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5431, 1)]) [(364, 1), (577, 1), (2758, 1), (5430, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_9 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5404, 0), (5404, 5431, 1)]) [(1919, 1), (2346, 1), (2729, 1), (5403, 1), (5922, 1)] q = true := tab_ok (by decide +kernel)
theorem ep_last : domOk 5419 [(5420, 5431)] = true := by decide +kernel
theorem ep_poll : headOf 5419 ≤ 5417 ∧ headOf 5415 ≤ 5414 ∧ (cutOf 5417).isSome ∧ predT 5417 = [5407, 5415, 5416] ∧ (match line 5407 with | (some (r, true), .bra 5417) => (look (bankAt 5407) r).any fun c => tries 5407 c fun w _ l _ v => !(Nat.beq w 8 && Nat.beq l 0) || Nat.beq v 0 | _ => false) = true := by decide +kernel
theorem in_bar : ∀ w < 16, (w < 4 → w ∈ barW 1) ∧ (4 ≤ w → w ∈ barW 9) ∧ (8 ≤ w → w ∈ barW 2) := by
  intro w hw
  interval_cases w <;> simp [barW]
theorem not_ep : ∀ p ∈ [364, 577], ∀ r < 2, (roleAt p).testBit (2 * 8 + r) = false := by decide +kernel

namespace World
/-- The epilogue has come to barrier 1 once and to barrier 9 once when it says farewell. -/
theorem ep_bars {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i ∈ [2758, 4903, 5393, 5411, 5414, 5416]) :
    cntL (barLs 1) (W.st t) i = (if W.pc t i = 2758 then 0 else 1) ∧ cntL (barLs 9) (W.st t) i = if W.pc t i < 5411 then 0 else 1 := by
  have hl := (W.way t).pc_lt hi
  have k1 := fun {a} => (W.way t).pot ep_1 hi.le (a := a) hl
  have k2 := fun {a} => (W.way t).pot ep_9 hi.le (a := a) hl
  rw [cntL1, cntL9]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h] <;> rw [show (W.st t i).pc = _ from h] at k1 k2 <;> have k1 := k1 rfl <;> have k2 := k2 rfl <;>
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k1 k2 <;> refine ⟨by simp; omega, by simp; omega⟩

/-- Whoever has issued an event has a record there. -/
theorem in_run {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h
  cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- The block's thread that adds has polled when it comes to line 5419. -/
theorem poll_there {t : Thread k} (hw : wp t = 8) (hln : ln t = 0) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5419) : ∃ j < i, W.pc t j = 5414 ∨ W.pc t j = 5416 := by
  have T := W.way t
  obtain ⟨h1, h2, h3, h4, h5⟩ := ep_poll
  obtain ⟨-, a2, a3, -⟩ := T.at_ hi.le h (by decide) h1 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (5419 - 5417) = m + 1 := by
    cases h : i - (5419 - 5417) with
    | zero => rw [h] at a2; exact absurd (T.pc0.symm.trans a2) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at a2 a3
  have hml : m < (W.runs t).length := by omega
  have h6 := came_from W hml a2 (by decide) h3
  rw [h4] at h6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with h6 | h6 | h6
  · exfalso
    split at h5
    · rename_i r hl
      obtain ⟨c, h7, h8⟩ := (Option.any_eq_true _ _).1 h5
      have c1 := (took_br hml h6 hl h7).1 (by change (W.st t (m + 1)).pc ≠ _; rw [a2]; decide)
      have hpm : W.Past t m := hp.mono (by omega)
      obtain ⟨σ, h9, -⟩ := tries_ok h8 (fit hml.le hpm (by rw [h6]; decide)).1 (h6 ▸ role hml hpm (by rw [h6]; decide)) (rk_lt t) (W.wp_lt t) (ln_lt t)
      rw [hw, hln] at h9
      simp at h9
      exact c1 h9
    · cases h5
  · obtain ⟨-, b2, b3, -⟩ := T.at_ hml.le h6 (by decide) h2 (by decide)
    exact ⟨m - (5415 - 5414), by omega, .inl b2⟩
  · exact ⟨m, by omega, .inr h6⟩

/-- **Before the block's atom** comes all that its threads did before the farewell. -/
theorem fore_atom {e1 a : W.E} {u z : Thread k} {i1 iz j1 : Nat} {y1 y : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (ha : W.H.ev a = .own z (z, iz) 0 y) (hc : u.1.val = z.1.val) (hz : wp z = 8) (hpc : W.pc z iz = 5411) (hu : Fore W u i1) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 a = false) : W.H.BasePath e1 a := by
  have hiz := in_run ha
  have hi1 := in_run h1
  have hpz := past_of ha
  have hpu := past_of h1
  obtain ⟨b1, b9⟩ := ep_bars hiz (by rw [hpc]; decide)
  rw [hpc] at b1 b9
  have w16 := W.wp_lt u
  unfold Fore at hu
  split at hu
  · exact bar_cross (b := 1) h1 ha hc ((in_bar _ w16).1 (by assumption)) (by rw [hz]; decide) hu.2 (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; rw [hu.1, b1]; decide) c1 c2
  split at hu
  · exact bar_cross (b := 9) h1 ha hc ((in_bar _ w16).2.1 (by omega)) (by rw [hz]; decide) hu.2 (by change cntL (barLs 9) _ _ < cntL (barLs 9) _ _; rw [hu.1, b9]; decide) c1 c2
  have h8 : 8 ≤ wp u := by omega
  by_cases h2 : W.pc u i1 ∈ barLs 2
  · have h3 : W.pc u i1 = 4903 ∨ W.pc u i1 = 5393 := by
      have h2 : W.pc u i1 = 4903 ∨ W.pc u i1 = 5393 ∨ W.pc u i1 = 5406 ∨ W.pc u i1 = 5419 := by simpa [barLs] using h2
      rcases h2 with h2 | h2 | h2 | h2
      · exact .inl h2
      · exact .inr h2
      · exact absurd h2 hu.2
      · have := (ep_counts hi1 (by rw [h2]; decide)).2.1
        rw [h2, hu.1] at this; cases this
    have b9' := (ep_bars hi1 (by rcases h3 with h | h <;> rw [h] <;> decide)).2
    exact bar_cross (b := 9) h1 ha hc ((in_bar _ w16).2.1 (by omega)) (by rw [hz]; decide) (by change W.pc u i1 ∉ barLs 9; rcases h3 with h | h <;> rw [h] <;> decide)
      (by change cntL (barLs 9) _ _ < cntL (barLs 9) _ _; rw [b9', b9]; rcases h3 with h | h <;> rw [h] <;> decide) c1 c2
  · have hz8 : 8 ≤ wp z := by omega
    have b6 := (ep_counts hiz (by rw [hpc]; decide)).2.1
    rw [hpc] at b6
    obtain ⟨jz, f1, f2, -⟩ := (W.way z).last_visit (K := 5406) (i := iz) (n := 0) b6
    have f2 : W.pc z jz = 5406 := f2
    have f3 : cntL (barLs 2) (W.st z) jz < cntL (barLs 2) (W.st z) iz := by
      have := cntL_mono (L := barLs 2) (st := W.st z) (show jz + 1 ≤ iz from f1)
      simp only [cntL] at this; rw [ite_eq_left (show (W.st z jz).pc ∈ barLs 2 by rw [show (W.st z jz).pc = _ from f2]; decide)] at this; omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 2) (W.st z) iz ≠ 0 by omega)
    have z2 : wp z ∈ barW 2 := by rw [hz]; decide
    have u2 : wp u ∈ barW 2 := (in_bar _ w16).2.2 h8
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 2) ha z2 hn
    obtain ⟨iu, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := cntL (barLs 2) (W.st z) jz) (by omega) hc u2
    have g5 := last_same hc.symm hz8 h8 (by omega) g1 (hpz.mono f1.le) g2 (.inl f2) g3 g4
    rw [f2] at g5
    refine bar_cross (b := 2) h1 ha hc u2 z2 h2 (lt_of_le_of_lt ?_ f3) c1 c2
    by_contra hgt
    have h3 : iu < i1 := by
      by_contra h3
      have := cntL_mono (L := barLs 2) (st := W.st u) (show i1 ≤ iu by omega)
      have g4 : cntL (barLs 2) (W.st u) iu = _ := g4
      exact hgt (by change cntL (barLs 2) _ _ ≤ _; omega)
    have h4 := (W.way u).cnt_mono (K := 5406) (show iu + 1 ≤ i1 from h3)
    simp only [cnt] at h4
    rw [ite_eq_left (show (W.st u iu).pc = 5406 from g5), hu.1] at h4
    omega

/-- **After a poll of the block's** comes all that its threads do after the farewell. -/
theorem aft_poll {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) (c2 : W.H.tcgen05 e2 = false) :
    ∃ (z : Thread k) (j : Nat), j < (W.runs z).length ∧ W.Past z (j + 1) ∧ (W.pc z j = 5414 ∨ W.pc z j = 5416) ∧ ∀ {r : W.E} {jr : Nat} {y : Ev Loc}, W.H.ev r = .own z (z, j) jr y → W.H.tcgen05 r = false → W.H.BasePath r e2 := by
  obtain ⟨z, hc, hz, hl⟩ := W.thread t.1.val 8 0 (W.set.cta t) (by decide) (by decide)
  have w16 := W.wp_lt t
  rcases ht with ⟨h4, hn⟩ | ⟨h8, hn⟩
  · have t1 : wp t ∈ barW 1 := (in_bar _ w16).1 h4
    have z1 : wp z ∈ barW 1 := by rw [hz]; decide
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h2 t1 hn
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 1) (by decide) hc z1
    have h5 : W.pc z iz = 5430 := by
      have g3 : W.pc z iz = 364 ∨ W.pc z iz = 577 ∨ W.pc z iz = 2758 ∨ W.pc z iz = 5430 := by simpa [barLs] using g3
      have no : ∀ p ∈ [364, 577], W.pc z iz ≠ p := fun p hp h => by
        have := role g1 g2 (by rw [h]; exact (by decide : ∀ p ∈ [364, 577], 24 ≤ p) p hp)
        rw [h, hz, not_ep p hp _ (rk_lt z)] at this; cases this
      rcases g3 with h | h | h | h
      · exact absurd h (no _ (by decide))
      · exact absurd h (no _ (by decide))
      · have := (ep_bars g1 (by rw [h]; decide)).1
        rw [h] at this
        have g4 : cntL (barLs 1) (W.st z) iz = 1 := g4
        rw [g4] at this; cases this
      · exact h
    obtain ⟨m, a1, a2, -⟩ := (W.way z).since_dom ep_last g1.le (by rw [show (W.st z iz).pc = _ from h5]; rfl) ((W.way z).pc_lt g1)
    obtain ⟨j, a3, a4⟩ := poll_there hz hl (by omega) (g2.mono a1.le) a2
    refine ⟨z, j, by omega, g2.mono (by omega), a4, fun hr c => bar_cross (b := 1) hr h2 hc z1 t1 (by change W.pc z j ∉ barLs 1; rcases a4 with h | h <;> rw [h] <;> decide) ?_ c c2⟩
    have := (ep_bars (W := W) (t := z) (i := j) (by omega) (by rcases a4 with h | h <;> rw [h] <;> decide)).1
    change cntL (barLs 1) _ _ < cntL (barLs 1) _ _
    rw [hn, this]; split <;> decide
  · obtain ⟨m, a1, a2, -⟩ := (W.way t).last_visit (K := 5419) (i := i2) (n := 0) hn
    have a2 : W.pc t m = 5419 := a2
    have hi2 := in_run h2
    have hp2 := past_of h2
    have a3 : cntL (barLs 2) (W.st t) m < cntL (barLs 2) (W.st t) i2 := by
      have := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ i2 from a1)
      simp only [cntL] at this; rw [ite_eq_left (show (W.st t m).pc ∈ barLs 2 by rw [show (W.st t m).pc = _ from a2]; decide)] at this; omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 2) (W.st t) i2 ≠ 0 by omega)
    have z2 : wp z ∈ barW 2 := by rw [hz]; decide
    have t2 : wp t ∈ barW 2 := (in_bar _ w16).2.2 h8
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 2) h2 t2 hn'
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := cntL (barLs 2) (W.st t) m) (by omega) hc z2
    have g5 := last_same hc.symm h8 (by omega) (by omega) g1 (hp2.mono a1.le) g2 (.inr a2) g3 g4
    rw [a2] at g5
    obtain ⟨j, b3, b4⟩ := poll_there hz hl g1 g2 g5
    refine ⟨z, j, by omega, g2.mono (by omega), b4, fun hr c => bar_cross (b := 2) hr h2 hc z2 t2 (by change W.pc z j ∉ barLs 2; rcases b4 with h | h <;> rw [h] <;> decide) ?_ c c2⟩
    have g4 : cntL (barLs 2) (W.st z) iz = _ := g4
    have := cntL_mono (L := barLs 2) (st := W.st z) b3.le
    change cntL (barLs 2) _ _ < cntL (barLs 2) _ _
    omega

/-- **What any thread did before the farewell is before what any thread does after it.** -/
theorem grid_cross {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hu : Fore W u i1) (ht : Aft W t i2)
    (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  obtain ⟨z', j, hj, hp, hpc, h4⟩ := aft_poll h2 ht c2
  have hg : (4, 5411) ∈ gates := by decide
  obtain ⟨r, c, m, hr, h5⟩ := gate_heard hg hj hp hpc
  obtain ⟨z, iz, n, a, g1, g2, g3, g4, g5, g6⟩ := h5 _ (W.set.cta u)
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, g5]
  have cr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, hr]
  exact ((fore_atom h1 g5 g1.symm (gate_who hg g2 g3 g4).1 g4 hu c1 ca).trans (g6.base (not_restrictedFence_acc g5) (not_restrictedFence_acc hr))).trans (h4 hr cr)

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.grid_cross
