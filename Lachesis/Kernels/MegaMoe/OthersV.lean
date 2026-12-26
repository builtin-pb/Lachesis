import Kernels.MegaMoe.OthersU
import Kernels.MegaMoe.PlacesM

/-! # The first warps' waits after the pulls -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

theorem togV : ∀ p ∈ [867, 1127, 1141, 1159, 1168], together p = true ∧ (line p).2.mask.isSome := by decide +kernel
theorem barV : ∀ p ∈ [867, 1127, 1141, 1159, 1168], p ∈ barLs 0 ∧ p ≠ 5923 ∧ (∀ w < 16, barOf p w = 0) ∧ barI (line p).2 = true := by decide +kernel

namespace World
/-- **Nobody halts at a line of barrier 0** to which the first warps of its block come for one phase. -/
theorem no_day_bar (S : W.Stopped) {p : Nat} {x : Nat → Nat} (hp5 : p ∈ [867, 1127, 1141, 1159, 1168]) (hpc : W.pc t i = p) (H : ∀ u : Thread k, u.1 = t.1 → wp u < 4 → W.Comes u p 0) (lap : ∀ {u : Thread k} {i : Nat}, u.1 = t.1 → wp u < 4 → i < (W.runs u).length → W.Past u i → W.pc u i = p → cntL (barLs 0) (W.st u) i = n) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  obtain ⟨b1, b2, b3, b4⟩ := barV p hp5
  have hw : wp t ∈ barW (0 : Fin 16) := bar_warp (b := 0) hs (by rw [hpc]; exact b3) (by rw [hpc]; exact b4)
  refine no_bar S (b := 0) (m := n) (fun u hu hw' => ?_) h (by rw [hpc]; exact b1) hw (lap rfl (in0.1 hw) hs.lt hs.past hpc)
  obtain ⟨i', h1, h2, h3, -, h5⟩ := H u hu (in0.1 hw')
  exact ⟨i', h1, h2, by rw [h3]; exact b1, lap hu (in0.1 hw') h1 h2 h3, h5⟩

/-- Who stands at line 867 is of a block of 1 to 16. -/
theorem at867 (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 867) : 1 ≤ t.1.val ∧ t.1.val ≤ 16 := by
  have T := W.way t
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := line853
  constructor
  · by_contra hc
    obtain ⟨j, h1, h2, -⟩ := T.since_dom l4 hi.le (by rw [show (W.st t i).pc = 867 from hpc]; decide) (T.pc_lt hi)
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans h2) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have h3 := came_from W (show m < (W.runs t).length by omega) h2 (by decide) l5
    rw [l6] at h3
    exact ways0 (W := W) (show t.1.val = 0 by omega) (579, 852) (by simp [blkWays]) m (by omega) (hp.mono (by omega)) (List.mem_singleton.1 h3) h2
  · have h1 := T.passed1 (i := i) (p := 867) (q := 853) (r := 645) (u := 1013) hi.le hpc (by decide) (by rw [l3]; decide) (by decide) l1 l2 (by decide)
    simp only [Term.eval, op_mov, op_gt, blk_num hi.le] at h1
    have := W.set.cta t
    by_contra hc
    rw [ite_eq_left (by omega)] at h1; cases h1

variable (S : W.Stopped) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem not_pull (h : W.pc t i ∈ 119 :: 146 :: 241 :: [280, 310, 346, 364, 533, 551, 577, 627, 663, 800, 819]) : ¬W.Rests t i := fun hr => by
  by_cases h5 : W.pc t i = 577
  · exact no_577 S T (.inl h5) hr
  · exact no_early S (by simp only [List.mem_cons] at h ⊢; tauto) hr

theorem come_867 (hw : wp t < 4) (hc : 1 ≤ t.1.val ∧ t.1.val ≤ 16) : W.Comes t 867 0 :=
  all_come S told_all_right (P := fun t => wp t < 4 ∧ 1 ≤ t.1.val ∧ t.1.val ≤ 16) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 867 (by simp)).1 (togV 867 (by simp)).2 (fun {t i} hw hs => stand_ahead a867 (mask_low hw.1) (ways1 hw.2) hs fun hr h => not_pull S T h hr) (by decide) t ⟨hw, hc⟩
theorem no_867 (hpc : W.pc t i = 867) : ¬W.Rests t i := fun h => by
  have hc := at867 (Stands.lt (.inl h)) (Stands.past (.inl h)) hpc
  refine no_day_bar S (n := 2) (x := id) (by simp) hpc (fun u hu hw => come_867 S T hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => ?_) h
  exact lapX (b := 0) t0.2.1 (by decide) (mask_low hw) (ways1 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)

/-- **Nobody halts at the wait for the total whose word its warp clears.** -/
theorem no_1020 (hpc : W.pc t i = 1020) : ¬W.Rests t i := fun h => by
  obtain ⟨j, a, hh, hat⟩ := id h
  have hi := hh.lt; have hp := hh.past
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨a1, a1', a2⟩ := at1020 hi hp hpc
  have w1 := last_warp hi hp (.inl hpc)
  obtain ⟨e, he⟩ : ∃ e, e = 4 * t.1.val + wp t - 4 := ⟨_, rfl⟩
  rw [← he] at a2
  obtain ⟨c, z, rfl, hc⟩ := hh.spin hat ((congrArg line hpc).trans adr1020.1) (.inl rfl) a2 (by omega) (by omega) (by omega) (by decide)
  have hl := (exw_at W (o := 17152) (e := e) (by omega)).1
  have hN : rowsOf C (rows k) e ≤ 17280 := (told_lanes W).each _ (by omega)
  obtain ⟨a, b1, b2, b3⟩ := total_last S (show e < 16 by omega) fun {w t' i' j' b l} g1 g2 g3 g4 g5 g6 g7 => by
    -- its own warp clears it, behind a meeting to which this lane has not come
    obtain ⟨i1, n, rc', e1, e2, e3⟩ := own_pos g1
    cases e1
    have hi' := (List.getElem?_eq_some_iff.1 e2).1
    have hp' := past_of g1
    obtain ⟨st', e4, e5⟩ := Option.bind_eq_some_iff.1 e3
    obtain ⟨w', ad, x, hln⟩ := zero_form (W.nx e2).lt g6
    obtain ⟨y, v1, k3, k4, k5⟩ := store_fp W.set (W.nx e2) (valid_of_ev g1 (by simp) e2) hln rfl (List.mem_of_getElem? e4) (List.mem_of_getElem? e5)
    obtain rfl : ((ad, w' * 1) : Src Nat × Nat) = y := List.singleton_inj.1 k3
    obtain ⟨j3, k6, k7⟩ := k5 l (by simp only [Exec.In, Exec.fp, g1] at g4; exact g4)
    obtain ⟨q, hq, hl'⟩ := exw_mem g3
    have k8 := KLaunch.allocLoc_inj k7 hl'
    have h1124 : W.pc t' i' = 1124 := (zero_word' hi' hp' g6 hln k4 (by omega) k8 (s := 8) (.inl ⟨by omega, by omega, rfl⟩)).2 (by omega)
    have w2 := last_warp hi' hp' (.inr h1124)
    obtain ⟨c1, c2, c3⟩ := at1124 hi' hp' h1124
    have hw8 : w' = 8 ∧ v1 = bufA k + 17152 + 8 * (4 * t'.1.val + wp t' - 4) := by
      have h1 := (congrArg line h1124).symm.trans hln
      have h2 := line1124.1
      rw [h1] at h2
      have h3 := List.singleton_inj.1 h2
      have h4 : ad = .disp 834 64 17152 := congrArg Prod.fst h3
      have h5 : w' * 1 = 8 := congrArg Prod.snd h3
      rw [h4, c3] at k4
      exact ⟨by omega, (Option.some.inj k4).symm⟩
    have hex : 4 * t.1.val + wp t = 4 * t'.1.val + wp t' := by
      obtain ⟨rfl, rfl⟩ := hw8; omega
    have hm : Mate t t' := ⟨Fin.ext (by omega), by omega⟩
    have h0 := (W.way t).pot lastT_ok hi.le ((W.way t).pc_lt hi) (a := 0) (by rw [show (W.st t i).pc = 1020 from hpc]; decide)
    have h1 := (W.way t').pot lastT_ok hi'.le ((W.way t').pc_lt hi') (a := 1) (by rw [show (W.st t' i').pc = 1124 from h1124]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1
    have one : ∀ (st : Nat → State) (i : Nat), cntL [1121] st i = cnt st 1121 i := fun st i => by rw [cntL_head (by simp), cntL_none, Nat.add_zero]
    obtain ⟨i2, a', j2, y', q1, q2, q3, q4, -⟩ := warp_heard (L := [1121]) (n := 0) hm (by decide +kernel) g1 g2 (by rw [one]; omega)
    have q2 : W.pc t i2 = 1121 := List.mem_singleton.1 q2
    rcases hh.last q4 with h2 | ⟨h2, -⟩
    · have := (W.way t).cnt_mono (K := 1121) (show i2 + 1 ≤ i from h2)
      simp only [cnt, show (W.st t i2).pc = 1121 from q2, ite_true] at this; omega
    · subst h2; omega
  refine hh.number S (exw_bits W) (by intro h0; rw [show exw k 17152 e = [] from h0] at hl; cases hl) b1 b2 (by rw [hl]; omega) b3 (hc _ ?_)
  rw [op_lt, ite_eq_right (by omega)]
end World
end Lachesis.MegaMoe
