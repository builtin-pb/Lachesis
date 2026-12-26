import Kernels.MegaMoeEightGpus.PoolG
import Kernels.MegaMoeEightGpus.PoolR

/-! # Who reads there, and what he has heard before -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- A place that a turn has is, in its tile, one of the rows of the tile's task. -/
theorem place_in (S : Sums W) {t : Thread k} {i c n kd b r : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hT : Turning (W.pc t i)) (hk : kd = 1 ∨ kd = 2) (h0 : W.Posted c n 0 kd) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) (hb : W.place t i / 192 = b) : W.place t i % 192 < r := by
  obtain ⟨e, -, x, hx, hpl⟩ := place_row S hi hp hT
  obtain ⟨e', h1⟩ := word_all h0 (x' := 1) (by decide)
  obtain ⟨q, h2⟩ := word_all h0 (x' := 2) (by decide)
  obtain ⟨-, a1, a2, rfl⟩ := post_words S h0 hk h1 h2 h4 h5
  obtain ⟨c1, c2⟩ := Arith.spot_is (N := rowsFor k C) hx
  obtain ⟨d1, d2⟩ := Arith.row_in hx
  rw [hpl] at hb ⊢
  obtain ⟨rfl, rfl⟩ := Arith.block_one d1 a1 (c1.symm.trans (hb.trans a2))
  rw [c2]; exact d2

/-- **Who reads a byte that is written for a place has heard the place's add**: a load of the epilogue, of a weight or an origin; or a copy of the tokens' loader's, behind a fence for what the device's memory holds. -/
theorem take_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {e : W.E} {o : Nat} (me : W.Mine e) (hm : W.H.IsMemOp e) (hw : ¬W.H.Writes e) (hl : W.H.In e (buf k o)) (hR : Pooled o) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.Spot t i o) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf (W.place t i) u iu a ∧ W.H.tcgen05 a = false ∧
      ((∃ v r j A, W.H.ev e = .own v r j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r A 4, .read .weak .ret (W.H.rv e)⟩)) ∧ ¬(391748352 ≤ o ∧ o < 1272552192) ∧ W.H.BasePath a e ∨
        ∃ v iv b i0 g m, Dev W e v iv b ∧ W.H.issueOf e = some i0 ∧ W.H.address e = some (C.buffer k.r k.r) ∧ W.H.ev g = .own v (v, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g i0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hT : Turning (W.pc t i) := (by unfold Turning; decide : ∀ p ∈ 757 :: pullSt, Turning p) _ h1
  have hlt := place_lt S hi hp hT
  have hsc := scr_lt (show W.place t i % 192 < 192 from Nat.mod_lt _ (by decide))
  have hll := ln_lt t
  have name : 192 * (W.place t i / 192) + W.place t i % 192 = W.place t i := Nat.div_add_mod _ _
  have l2 : W.pc t i ≠ 721 ∨ ln t < 24 := by have := h2.2; omega
  simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases take_by S TN me hm hw hl hR with ⟨v, iv, c, n, x, u, g1, g2, g3, g4, g5, g6, g7, g8⟩ | ⟨v, iv, c, w, n, s, x, u, g1, g2, g2', g3, g4, g5, g7, g8⟩ | ⟨v, iv, i0, b, c, g1, g2, g3, g4, g5, g6⟩
  · -- a weight
    have hb : W.ρ v iv 27612 < 640 := (weight_at TN (ev_len g1) (past_of g1) g2).2.choose_spec.2.2.2.1
    have hr : wtRow (wp v) (ln v) c < 192 := by
      have := W.wp_lt v; have := ln_lt v
      have hc : c ≤ 64 := (by decide : ∀ x ∈ wtLd, x.2 ≤ 64) _ g2
      unfold wtRow; omega
    have hpl : W.place t i = 192 * W.ρ v iv 27612 + wtRow (wp v) (ln v) c := by
      rcases h1 with h | h | h | h | h | h | h <;> rw [h] at h3 h4 l2 <;> simp only [putAt, putLen, reduceIte, Nat.reduceEqDiff] at h3 h4 <;> omega
    have hpc := List.all_eq_true.1 ld_paths.1 _ g2
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hpc
    obtain ⟨r, h5⟩ := word_all g5 (x' := 5) (by decide)
    have hin := place_in S hi hp hT (.inl rfl) g5 g6 h5 (by omega)
    obtain ⟨u', iu, a, d1, d2, d3⟩ := first_heard S TN O g1 (by simp [Exec.tcgen05, g1]) g3 (.inl (by omega)) g4 g5 g6 h5 (x := W.place t i % 192) hin
    rw [show 192 * W.ρ v iv 27612 + W.place t i % 192 = W.place t i by omega] at d1
    exact ⟨u', iu, a, d1, d2, .inl ⟨⟨v, _, _, _, by rw [show W.H.rv e = u by simp [Exec.rv, Exec.acc?, g1, Op.rv?, Op.mapR]]; exact g1⟩, by omega, d3⟩⟩
  · -- an origin
    have hb := (origin_at TN (ev_len g1) (past_of g1) g2).2.2.choose_spec.choose_spec.2.2.1
    have hr : owRow (wp v) (ln v) c < 192 := by
      have := W.wp_lt v; have := ln_lt v
      have hc : c ≤ 88 := (by decide : ∀ x ∈ owLd, x.2.1 ≤ 88) _ g2
      unfold owRow; omega
    have hpl : W.place t i = 192 * W.ρ v iv 27612 + owRow (wp v) (ln v) c := by
      rcases h1 with h | h | h | h | h | h | h <;> rw [h] at h3 h4 l2 <;> simp only [putAt, putLen, reduceIte, Nat.reduceEqDiff] at h3 h4 <;> omega
    have hpc := List.all_eq_true.1 ld_paths.2 _ g2
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hpc
    obtain ⟨r, h5⟩ := word_all g5.1 (x' := 5) (by decide)
    have hin := place_in S hi hp hT (.inr rfl) g5.1 g5.2.1 h5 (by omega)
    obtain ⟨u', iu, a, d1, d2, d3⟩ := second_heard S TN O g1 (by simp [Exec.tcgen05, g1]) g3 (.inl (by omega)) g4 g5 h5 (x := W.place t i % 192) hin
    rw [show 192 * W.ρ v iv 27612 + W.place t i % 192 = W.place t i by omega] at d1
    exact ⟨u', iu, a, d1, d2, .inl ⟨⟨v, _, _, _, by rw [show W.H.rv e = u by simp [Exec.rv, Exec.acc?, g1, Op.rv?, Op.mapR]]; exact g1⟩, by omega, d3⟩⟩
  · -- a loader's copy
    obtain ⟨-, h9⟩ := loader_copy S g1 g2 g5 hw hm hl
    have hiv := ev_len g2
    have hpv := past_of g2
    obtain ⟨n, a1, a2, -, a4, a5, -⟩ := la_words hiv hpv (by omega)
    rw [g6] at h9 a2
    have hr := task_height S (kd := 1) (by decide) a2 a4 a5
    obtain ⟨s3, a3⟩ := word_all a2 (x' := 3) (by decide)
    have hb := tile_low S ⟨a2, a4, a3⟩ (by decide)
    have hstep := step_low hiv.le (by omega : 1380 ≤ W.pc v iv ∧ W.pc v iv < 1429)
    have h56 : W.ρ v iv 119969 < 56 := by
      obtain ⟨n7, -, b2, -, -, -, a7⟩ := la_words hiv hpv (by omega)
      rcases posted_kind b2 a7 with h | ⟨-, h⟩ | ⟨-, h⟩ <;> [omega; skip; skip] <;> rw [h] at hstep <;> omega
    have hpl : W.place t i / 192 = W.ρ v iv 9892 := by
      simp only [rowsA, rowsS, List.getD_cons_succ, List.getD_cons_zero] at h9
      rcases h1 with h | h | h | h | h | h | h <;> rw [h] at h3 h4 l2 <;> simp only [putAt, putLen, reduceIte, Nat.reduceEqDiff] at h3 h4 <;> rcases h9 with ⟨-, z, hz, x, hx, rfl⟩ | ⟨-, z, hz, x, hx, rfl⟩ <;> omega
    have hin := place_in S hi hp hT (.inl rfl) a2 a4 a5 hpl
    have hg : W.H.tcgen05 i0 = false := by
      obtain ⟨i1, q1, c1, q2, q3⟩ := g3.ev
      rw [g1] at q1; cases q1
      rw [g2] at q2; cases q2
      rcases q3 with rfl | rfl <;> simp [Exec.tcgen05, g2, AsyncOp.tcgen05, AsyncOp.committed]
    obtain ⟨u', iu, a, g, m, d1, d2, d3, d4, d5⟩ := loader_heard S TN O g2 hg (by omega) a1 a2 a4 a5 hin
    rw [← hpl, name] at d1
    exact ⟨u', iu, a, d1, d2, .inr ⟨v, iv, b, i0, g, m, g3, by simp [Exec.issueOf, g1], g4, d3, d4, d5⟩⟩
end World
end Lachesis.MegaMoeEightGpus
