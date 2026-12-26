import Kernels.MegaMoe.PoolN
import Kernels.MegaMoe.RestA
import Kernels.MegaMoe.LackS4
import Kernels.MegaMoe.CellsV
import Kernels.MegaMoe.MidF

/-! # A row of the results is one lane's in one task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem out_tab : ∀ x ∈ Epi.outG, (x.2.2.1 - 1, x.2.2.2.2) ∈ owLd ∧ x.2.2.2.2 ≤ 112 ∧ 8 ∣ x.2.2.2.2 ∧ within Epi.path1 (x.2.2.1 - 1) = false ∧ within Epi.path2 (x.2.2.1 - 1) = true ∧ x.1 ∈ Epi.devL ∧ 2948 ≤ x.1 ∧ x.1 < 5391 ∧ (tab Epi.segT x.1).isSome = true ∧ within [(3590, 3612), (4223, 4246), (4862, 4885)] x.1 = false ∧ within Epi.tailL x.1 = false ∧ (2930 ≤ x.2.2.1 - 1 ∧ x.2.2.1 - 1 < 4923 ∨ 4924 ≤ x.2.2.1 - 1 ∧ x.2.2.1 - 1 < 5395) := by decide +kernel
theorem ow_taps : ∀ x ∈ owLd, gtaps (line x.1).2 ≠ [] := by decide +kernel
theorem out_same : ∀ x ∈ Epi.outG, ∀ x' ∈ Epi.outG, x.2.2.2.2 = x'.2.2.2.2 → x = x' := by decide

namespace World
/-- **A row is at one place only.** -/
theorem row_place {p p' x : Nat} (h : W.At p x) (h' : W.At p' x) : p = p' ∧ x < 17280 := by
  obtain ⟨R, f, e, s, h1, h3, h2, h4, u, j, a, u1, rfl, u3, u4, u5, u6, -⟩ := h.listed
  obtain ⟨R', f', e', s', h1', h3', h2', h4', u', j', a', u1', u2', u3', u4', u5', u6', -⟩ := h'.listed
  have hrow := (at335 u5 u6 u1).2.1
  have hR := (out_room W).2.2.2
  obtain rfl : u' = u := by
    have e1 := row_def u; have e2 := row_def u'
    rw [u2', e1] at e2
    clear e1
    have := (at335 u5 u6 u1).1; have := (at335 u5' u6' u1').1; have := ln_lt u; have := ln_lt u'
    exact thr_ext (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, -, -, h335, -⟩ := edges340
  obtain rfl := pass_once (.tail _ (.head _)) u5 u5' u6 u6' u1 u1' h335 (by decide)
  obtain rfl := u3.symm.trans u3'
  obtain rfl := u4.symm.trans u4'
  subst h3 h3'
  exact ⟨h1.same (fun e e' _ h => cum_mono _ h) h1', by omega⟩

/-- **Where a store of results lies**: in the row that is at the lane's place of the task's block of rows. -/
theorem out_row_is (TN : Totals W N) {u : Thread k} {iu p br H v c n b s : Nat} (hi : iu < (W.runs u).length) (hp : W.Past u iu) (hx : (p, br, H, v, c) ∈ Epi.outG) (hpc : W.pc u iu = p) (hn : rnd W u iu = n + 1) (hj : Job W u.1 n 2 b s) (hw : 8 ≤ wp u)
    (h : ∃ j < iu, W.pc u j = H - 1 ∧ W.ρ u iu v = W.ρ u (j + 1) (ans (H - 1) 0) ∧ Epi.tk W u j = Epi.tk W u iu ∧ 2 * (wp u % 4) + ln u / 16 + 120 * ((wp u - 8) / 4) + c < W.ρ u iu 23676 % 2 ^ 32) :
    W.At (240 * b + (2 * (wp u % 4) + ln u / 16 + 120 * ((wp u - 8) / 4) + c)) (W.ρ u iu v) := by
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := h
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, -, -, -, o9⟩ := out_tab _ hx
  dsimp only at o1 o2 o3 o4 o5 o6 o7 o8 o9
  have hjl : j < (W.runs u).length := by omega
  have hpj := hp.mono j1.le
  have hb := job_low hj (by decide)
  -- the block's rows
  obtain ⟨n1, r1, r2, r3, r4, -⟩ := load_rows TN hi hp (by rw [hpc]; exact ⟨o7, o8⟩) hw
  obtain rfl : n = n1 := by omega
  obtain ⟨⟨uk, iuk, a2⟩, a3, -⟩ := id hj
  obtain ⟨e, he⟩ := a2.word (x' := 1) (by decide)
  obtain ⟨q0, hq0⟩ := a2.word (x' := 2) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := post_words ⟨_, _, a2⟩ (by decide) ⟨_, _, he⟩ ⟨_, _, hq0⟩ a3 r2
  rw [blocks_sum k C (by omega)] at c3
  have hBO : BlockOf (rowsOf C (rows k)) b (W.ρ u iu 23676) := ⟨e, by omega, q0, c2, c3, c4⟩
  rw [show W.ρ u iu 23676 % 2 ^ 32 = W.ρ u iu 23676 from Nat.mod_eq_of_lt (by omega)] at j5
  obtain ⟨R, q, f, S, s1, s2⟩ := seat_in W.told_all_right.each hBO j5
  obtain rfl : q = 240 * b + (2 * (wp u % 4) + ln u / 16 + 120 * ((wp u - 8) / 4) + c) := by omega
  -- the load
  obtain ⟨n2, d1, d2, d3, -, -, d4⟩ := Epi.epi_job TN hjl hpj (.inr (by rw [j2]; exact o5))
  have d5 : rnd W u iu = Epi.tk W u iu + 1 := (Epi.rnd_line hi hp (by rw [hpc]; exact o6)).1
  have d6 : rnd W u j = Epi.tk W u j + 1 := by
    rw [Epi.rnd_is hw]
    refine Epi.task_no hjl.le ?_
    have := (by decide : ∀ x ∈ Epi.outG, 4924 ≤ x.2.2.1 - 1 ∧ x.2.2.1 - 1 < 5391) _ hx
    dsimp only at this; omega
  obtain rfl : n = n2 := by omega
  rw [j2, o4] at d2
  have hbj : W.ρ u j 23468 = b := posted_one d2.2.1 a3
  have hln : W.ρ u j 2 = ln u := ln_num hjl.le
  have hwpj : W.ρ u j 284 = wp u := (fit hjl.le hpj (by omega)).1.base 284 rfl
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (ow_taps _ o1)
  rw [← j2] at hy
  obtain ⟨x, x1, x2⟩ := W.origin_read hjl (hp.mono j1) (c := c) (by rw [j2]; exact o1) S hy (by
    obtain ⟨-, b2⟩ := tap_at (List.all_eq_true.1 taps_ld.2 _ o1) hjl j2 y hy
    have hbf := buf hjl.le hpj (by rw [j2]; omega) (by rw [j2]; unfold len; omega)
    rw [b2, owT_eval (o := 155357956) (owRow_eval hwpj d4 hln (ln_lt u) hbj (by omega) o2) (by omega) hbf (buf_room W).2.1 (by decide)]
    congr 2; omega)
  rw [j3, ← j2, x2]; exact x1
end World
end Lachesis.MegaMoe
