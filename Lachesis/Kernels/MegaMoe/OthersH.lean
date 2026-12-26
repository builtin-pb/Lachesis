import Kernels.MegaMoe.OthersG

/-! # Nobody halts at a total's poll before the first barrier of the pulls, nor at that barrier -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec}

theorem tog1 : together 364 = true ∧ (line 364).2.mask.isSome ∧ together 2758 = true ∧ (line 2758).2.mask.isSome ∧ together 577 = true ∧ (line 577).2.mask.isSome := by decide +kernel

namespace World
/-- Past the farewell, whoever is of a barrier that the epilogue passes before it has arrived there. -/
theorem aft_met {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (ha : Aft W t i) (hc : W.H.tcgen05 e = false) {b : Fin 16} (hb : b = 1 ∨ b = 9) (hu : wp u ∈ barW b) :
    ∃ (iu : Nat) (x : Val) (a : W.E), W.pc u iu ∈ barLs b ∧ cntL (barLs b) (W.st u) iu = 0 ∧ W.H.ev a = .own u (u, iu) 2 (bArr u.1 b x) := by
  obtain ⟨z, j', hj, hp, hpc, -⟩ := aft_poll he ha hc
  obtain ⟨r, c, m, -, h4⟩ := gate_heard (o := 4) (p := 5411) (by decide) hj hp hpc
  obtain ⟨v, jv, n, a, h5, h6, h7, h8, h9, -⟩ := h4 u.1 (W.set.cta u)
  have hv := gate_who (o := 4) (p := 5411) (by decide) h6 h7 h8
  obtain ⟨b1, b2⟩ := ep_bars h6 (by rw [h8]; decide)
  rw [h8] at b1 b2
  have hv8 : wp v = 8 := hv.1
  obtain ⟨hcn, hvw⟩ : cntL (barLs b) (W.st v) jv = 0 + 1 ∧ wp v ∈ barW b := by
    rcases hb with rfl | rfl
    · exact ⟨b1, by rw [hv8]; decide⟩
    · exact ⟨b2, by rw [hv8]; decide⟩
  obtain ⟨i', -, x, y', a', q, -, -, hq⟩ := bar_back h9 hvw hcn
  obtain ⟨iu, x', a2, g1, g2, g3, g4, g5, -⟩ := bar_heard hq (Nat.one_pos) h5.symm hu
  exact ⟨iu, x', a2, g3, g4, by rw [g5, h5]⟩

/-- Nothing is past the farewell where a thread halts before its first line at such a barrier. -/
theorem no_aft (h : W.Rests u K) {b : Fin 16} (hb : b = 1 ∨ b = 9) (hu : wp u ∈ barW b) (hK : W.pc u K ∉ barLs b) (hk : cntL (barLs b) (W.st u) K = 0) {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) : ¬Aft W t i := fun ha => by
  obtain ⟨iu, x, a, h1, h2, h3⟩ := aft_met he ha hc hb hu
  obtain ⟨j0, a0, hh, -⟩ := h
  have h4 := hh.last h3
  rcases h4 with h4 | ⟨rfl, -⟩
  · have := cntL_mono (L := barLs b) (st := W.st u) (show iu + 1 ≤ K from h4)
    have h1 : (W.st u iu).pc ∈ barLs b := h1
    simp only [cntL, h1, ite_true] at this; omega
  · exact hK h1

/-- **What a total's word holds in the end.** -/
theorem told_last (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {e : Nat} (he : e < 16) (hno : ∀ {w : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev w = .own t (t, i) j y → W.H.tcgen05 w = false → ¬Aft W t i) :
    ∃ a, W.H.fp a = exw k 33536 e ∧ W.H.wv a = .num (rowsOf C (rows k) e + 4294967296) ∧ ∀ w l, l ∈ exw k 33536 e → W.LastW w l → w = a := by
  obtain ⟨a, ha⟩ := (final_there S R he).1
  obtain ⟨a1, a2, a3, a4⟩ := final_value ha
  refine ⟨a, a3, a4, fun w l hl hw => ?_⟩
  have hi := not_init_last hw a1 (by unfold Exec.In; rwa [a3]) a2
  obtain ⟨q, hq, hl'⟩ := exw_mem hl
  obtain ⟨t', i', j', b, g1, g2, g3, ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩ | g4⟩ := tell_write hw.2.1 hi hw.1 hl' (by omega)
  · omega
  · have := final_at g1 g4
    rw [show ln t' = e by omega] at this
    exact final_one this ha
  · exact absurd g4 (hno g1 g2)

/-- **Nobody halts at the wait for a total**, if nothing is past the farewell. -/
theorem no_total (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {x : Nat × Nat × Nat × Nat} (hx : x ∈ [(346, 248, 249, 247), (1199, 889, 890, 888)]) (hpc : W.pc t i = x.1) (hln : ln t < 16)
    (hno : ∀ {w : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev w = .own t (t, i) j y → W.H.tcgen05 w = false → ¬Aft W t i) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hat⟩
  obtain ⟨l1, l2, l3⟩ := total_waits.1 x hx
  have h118 : 118 ≤ W.pc t i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only at hpc <;> omega
  have N := W.nx (List.getElem?_eq_getElem h.lt)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hva : (W.st t i).val (env k d t) (.disp x.2.2.2 64 0) = some (bufA k + 33536 + 8 * ln t) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.1 from hpc]; exact l2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, buf h.lt.le h.past h118 N.lt, ln_num h.lt.le]
    exact congrArg some (ex_num (by omega) (by omega) h64)
  obtain ⟨c, z, rfl, hc⟩ := h.spin hat ((congrArg line hpc).trans l1) (.inl rfl) hva (by omega) (by omega) (by omega) (by decide)
  obtain ⟨a, a1, a2, a3⟩ := told_last S R hln hno
  have hle := rows_le W (e := ln t)
  refine h.number S (exw_bits W) (tell_tally W hln |>.ne |> fun _ => by intro h0; have := (exw_at W (o := 33536) (e := ln t) (by omega)).1; rw [show exw k 33536 (ln t) = [] from h0] at this; cases this) a1 a2 (by rw [(exw_at W (o := 33536) (e := ln t) (by omega)).1]; omega) a3 (hc _ ?_)
  rw [op_lt, ite_eq_right (by omega)]

theorem lap1 {m : Nat} (hi : i < (W.runs t).length) (h : tab [(0, 365, 0), (365, 578, 1), (616, 852, 1), (5924, 5929, 1), (578, 616, 2), (852, 1170, 2)] (W.pc t i) = some (m : Int)) : cntL (barLs 1) (W.st t) i = m := by
  have := lap_at ct1 (by decide) hi h; omega
theorem lap1' {m : Nat} (hi : i < (W.runs t).length) (h : tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5431, 1), (5431, 5432, 2)] (W.pc t i) = some (m : Int)) : cntL (barLs 1) (W.st t) i = m := by
  have := lap_at ct1' (by decide) hi h; omega
theorem in1 : wp t ∈ barW (1 : Fin 16) ↔ wp t < 4 ∨ 8 ≤ wp t ∧ wp t < 16 := by
  change wp t ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15] ↔ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem role_in {p m : Nat} (hs : W.Stands t i) (hpc : W.pc t i = p) (h24 : 24 ≤ p) (hm : roleAt p = m) : m.testBit (2 * wp t + rk t) = true := by
  have := role hs.lt hs.past (by omega); rwa [hpc, hm] at this

variable (S : W.Stopped) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k)))
include S R

theorem no_346 (hpc : W.pc t i = 346) : ¬W.Rests t i := fun h => by
  have hi := Stands.lt (.inl h); have hp := Stands.past (.inl h)
  have hw : wp t < 4 := by
    have h1 := role_in (.inl h) hpc (by decide) (total_waits.2.2.2.2.2.2)
    have := rk_lt t; have := W.wp_lt t
    have := (by decide : ∀ j < 32, (255 : Nat).testBit j = true → j < 8) _ (by omega) h1; omega
  have hln : ln t < 16 := by
    have h1 := (W.way t).passed1 (i := i) (p := 346) (q := 342) (r := 243) (u := 348) hi.le hpc (by decide) total_waits.2.2.2.2.1 (by decide) pull_tests.1.1 pull_tests.1.2 (by decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hi.le] at h1
    have := ln_lt t
    by_contra hc
    rw [ite_eq_left (by omega)] at h1; cases h1
  exact no_total S R (x := (346, 248, 249, 247)) (by simp) hpc hln (fun he hc => no_aft h (.inl rfl) (in1.2 (.inl hw)) (by rw [hpc]; decide) (lap1 hi (by rw [hpc]; rfl)) he hc) h

theorem no_1199 (hpc : W.pc t i = 1199) : ¬W.Rests t i := fun h => by
  have hi := Stands.lt (.inl h); have hp := Stands.past (.inl h)
  have hw : wp t = 7 := by
    have h1 := role_in (.inl h) hpc (by decide) (total_waits.2.2.2.2.2.1)
    have := rk_lt t; have := W.wp_lt t
    have := (by decide : ∀ j < 32, (16384 : Nat).testBit j = true → j = 14) _ (by omega) h1; omega
  have hln : ln t < 16 := by
    have h1 := (W.way t).passed1 (i := i) (p := 1199) (q := 1195) (r := 884) (u := 1201) hi.le hpc (by decide) total_waits.2.2.2.1 (by decide) total_waits.2.1 total_waits.2.2.1 (by decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hi.le] at h1
    have := ln_lt t
    by_contra hc
    rw [ite_eq_left (by omega)] at h1; cases h1
  refine no_total S R (x := (1199, 889, 890, 888)) (by simp) hpc hln (fun he hc => no_aft h (.inr rfl) (by rw [hw]; decide) (by rw [hpc]; decide) ?_ he hc) h
  have := lap_at ct9 (by decide) hi (a := 0) (by rw [hpc]; rfl); change cntL (barLs 9) _ _ = 0; omega

theorem come_364 (hw : wp t < 4) : W.Comes t 364 0 :=
  all_come S R (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog1.1 tog1.2.1 (fun {t i} hw hs => stand_ahead a364 (mask_low hw) shuns_nil hs fun hr h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact not_open S R (by simp [h]) hr
    · exact not_open S R (by simp [h]) hr
    · exact not_open S R (by simp [h]) hr
    · exact no_280 S R h hr
    · exact no_310 S R h hr
    · exact no_346 S R h hr) (by decide) t hw
omit S R in
theorem mask_ep (W : World k d C) (hw : 8 ≤ wp t) : (4294901760 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t; have := W.wp_lt t
  exact (by decide : ∀ j < 32, 16 ≤ j → (4294901760 : Nat).testBit j = true) _ (by omega) (by omega)
theorem come_2758 (hw : 8 ≤ wp t) : W.Comes t 2758 0 :=
  all_come S R (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') tog1.2.2.1 tog1.2.2.2.1 (fun {t i} hw hs => stand_ahead a2758 (mask_ep W hw) shuns_nil hs fun hr h => not_open S R (by simpa using h) hr) (by decide) t hw
/-- **Nobody halts at the first barrier of the pulls.** -/
theorem no_first (hpc : W.pc t i = 364 ∨ W.pc t i = 2758) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (1 : Fin 16) := bar_warp (b := 1) hs (by rcases hpc with h | h <;> rw [h] <;> decide) (by rcases hpc with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S (b := 1) (m := 0) (fun u hu hw => ?_) h (by rcases hpc with h | h <;> rw [h] <;> decide) hw (by rcases hpc with h | h; exacts [lap1 hs.lt (by rw [h]; rfl), lap1' hs.lt (by rw [h]; rfl)])
  rcases in1.1 hw with hw | ⟨hw, -⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_364 S R hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1 h1 (by rw [h3]; rfl), h5⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_2758 S R hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1' h1 (by rw [h3]; rfl), h5⟩

end World
end Lachesis.MegaMoe
