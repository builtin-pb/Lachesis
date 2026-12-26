import Kernels.MegaMoe.RestP
import Kernels.MegaMoe.OwnTurn
import Kernels.MegaMoe.PoolP

/-! # What a pull puts at a place of the pool is the row listed at its turn

A lane reads the row in its turn, and keeps it until it has put it at its place. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {N : Nat → Nat}

theorem kept_heads : (List.range len).all (fun p => (!ownBy p 105127 || Nat.beq p 395) && (!ownBy p 110243 || Nat.beq p 678)) = true := by decide +kernel
theorem kept_edges : (105127, some (Term.var 110243)) ∈ edge 851 395 ∧ (110243, some (Term.var 105127)) ∈ edge 656 678 ∧ (110243, some (Term.binary (.add 32) (.var 5404) (.lit 4294967295))) ∈ edge 677 678 := by decide +kernel

namespace World
/-- Row `x` is the `R`th of all experts' rows, in the order of their tables. -/
def Nth (W : World k d C) (N : Nat → Nat) (R x : Nat) : Prop := ∃ e ≤ 15, ∃ s < N e, R = cum N e + s ∧ x < 17280 ∧ W.Listed e s x

/-- A number among all rows is of one expert, at one place. -/
theorem _root_.Lachesis.MegaMoe.cum_one {e e' s s' : Nat} (he' : e' ≤ 15) (he : e ≤ 15) (h2 : s' < N e') (hs : s < N e) (h : cum N e' + s' = cum N e + s) : e' = e ∧ s' = s := by
  have mono : ∀ {a b : Nat}, a ≤ b → cum N a ≤ cum N b := fun h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (Nat.le_add_right _ _)
  have c1 := cum_succ N he
  have c2 := cum_succ N he'
  rcases Nat.lt_trichotomy e' e with h1 | h1 | h1
  · have := mono (show e' + 1 ≤ e from h1); omega
  · subst h1; exact ⟨rfl, by omega⟩
  · have := mono (show e + 1 ≤ e' from h1); omega

/-- **The rows that a lane holds**: lane 0 its own while its mate's turn is, and each its own when that has come. -/
structure Held (W : World k d C) (N : Nat → Nat) (t : Thread k) (i : Nat) : Prop where
  s : 0 < cnt (W.st t) 395 (i + 1) → W.ρ t i 105120 = 1 → ln t = 0 → W.Nth N (W.ρ t i 105121 - 592) (W.ρ t i 105127)
  r : 678 ≤ W.pc t i ∧ W.pc t i < 852 → (ln t = W.ρ t i 105120 → W.Nth N (W.ρ t i 105121) (W.ρ t i 110243)) ∧ (W.ρ t i 105120 = 1 → ln t = 0 → W.Nth N (W.ρ t i 105121 - 592) (W.ρ t i 110243))

/-- A lane whose turn it is has read the row of its number. -/
theorem held677 (hj : j < (W.runs t).length) (hp : W.Past t j) (h : W.pc t j = 677) (hq : W.pc t (j + 1) = 678) : W.Nth (rowsOf C (rows k)) (W.ρ t j 105121) (W.ρ t (j + 1) 110243) := by
  have TN := told_all_right W
  have T := W.way t
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hj h (q := 663) (by rw [turn_preds.2.2.2.1]; decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := here TN.toLanes hj hp (by rw [h]; decide)
  have kk : ∀ v ∈ [105121, 105632, 105634], W.ρ t j v = W.ρ t (j - (677 - 663)) v := fun v hv =>
    T.still' (q := 663) hj.le h (by decide) (by rw [turn_preds.2.2.2.1]; decide) (by decide) (t := .var v) (by revert v; decide)
  generalize hm : j - (677 - 663) = m at m1 m2 m3 m4 kk
  have hs := cum_succ (rowsOf C (rows k)) h1
  obtain ⟨x, hx, hl, hr⟩ := row_read (W := W) m1 (hp.mono m2) m3 (e := W.ρ t j 105632) (s := W.ρ t j 105121 - W.ρ t j 105634) (kk _ (by simp)).symm (by rw [kk 105121 (by simp), kk 105634 (by simp)])
  have h8 : W.ρ t j 5404 = x + 1 := by
    rw [← hr, ans_is W m1 (by decide) (by rw [m3]; decide), m3]
    exact m4 0 (by decide)
  have e := edge_far W hj h hq rfl kept_edges.2.2 (by decide)
  simp only [Term.eval, op_add, h8] at e
  refine ⟨_, h1, W.ρ t j 105121 - W.ρ t j 105634, by omega, by omega, ?_⟩
  rw [e, show (x + 1 + 4294967295) % 2 ^ 32 = x by omega]
  exact ⟨hx, hl⟩

theorem holds_rows : ∀ i < (W.runs t).length, W.Past t i → W.Held (rowsOf C (rows k)) t i := by
  have TN := told_all_right W
  have own1 : ∀ q < len, ownBy q 105127 = true → q = 395 := fun q hq ho => by
    have := List.all_eq_true.1 kept_heads q (List.mem_range.2 hq); rw [ho] at this; simp at this; exact this.1
  have own2 : ∀ q < len, ownBy q 110243 = true → q = 678 := fun q hq ho => by
    have := List.all_eq_true.1 kept_heads q (List.mem_range.2 hq); rw [ho] at this; simp at this; exact this.2
  have all1 : ((List.range len).all fun p => !ownBy p 105127 || Nat.beq p 395) = true := List.all_eq_true.2 fun q hq => by
    have := List.all_eq_true.1 kept_heads q hq; rw [Bool.and_eq_true] at this; exact this.1
  have all2 : ((List.range len).all fun p => !ownBy p 110243 || Nat.beq p 678) = true := List.all_eq_true.2 fun q hq => by
    have := List.all_eq_true.1 kept_heads q hq; rw [Bool.and_eq_true] at this; exact this.2
  intro i
  induction i with
  | zero =>
    intro hi hp
    have h0 : (W.st t 0).pc = 0 := (W.way t).pc0
    refine ⟨fun h => absurd h ?_, fun h => ?_⟩
    · simp [cnt, h0]
    · change 678 ≤ (W.st t 0).pc ∧ _ at h; omega
  | succ j ih =>
  intro hi hp
  have T := W.way t
  have hj : j < (W.runs t).length := by omega
  have hpj := hp.mono (Nat.le_succ j)
  have S := ih hj hpj
  have hTj := turns TN.toLanes j hj hpj
  have same : ∀ {K}, W.pc t (j + 1) ≠ K → cnt (W.st t) K (j + 1 + 1) = cnt (W.st t) K (j + 1) := fun {K} h => by
    rw [cnt_on, ite_eq_right h]; rfl
  have been : ∀ {l}, domOk 395 l = true → within l (W.pc t j) = true → 0 < cnt (W.st t) 395 (j + 1) := fun {l} h1 h2 => by
    have := T.dom h1 hj.le h2 (T.pc_lt hj); rw [cnt_on]; omega
  by_cases hq : W.pc t (j + 1) = 395
  · have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [pull_heads.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · have e2 : W.ρ t (j + 1) 105120 = 0 := edge_far W hj h hq rfl turn1.1 rfl
      exact ⟨fun _ h => (by rw [e2] at h; cases h), fun h => (by omega)⟩
    · have hb := been seat_doms.2.1 (by rw [h]; decide)
      obtain ⟨s1, s2, s3⟩ := hTj.p hb
      have e1 := edge_far W hj h hq rfl pull2.1 (by decide)
      have e2 := edge_far W hj h hq rfl turn1.2.1 (by decide)
      have e3 : W.ρ t (j + 1) 105127 = W.ρ t j 110243 := edge_far W hj h hq rfl kept_edges.1 (by decide)
      have hf := flip851 hj h (by omega)
      simp only [Term.eval, op_add] at e1 e2
      rw [hf] at e2
      have e1' : W.ρ t (j + 1) 105121 = W.ρ t j 105121 + 592 := by omega
      refine ⟨fun _ h1 h2 => ?_, fun h => by omega⟩
      rw [e1', e3, Nat.add_sub_cancel]
      exact (S.r (by omega)).1 (by omega)
  · have k1 : W.ρ t (j + 1) 105120 = W.ρ t j 105120 := stays W hj (by decide) (List.all_eq_true.1 turn_heads.1 105120 (by simp)) hq
    have k2 := stays W (t := t) hj (by decide) (List.all_eq_true.1 own395 105121 (by simp)) hq
    have k3 := stays W (t := t) hj (v := 105127) (by decide) all1 hq
    refine ⟨by rw [same hq, k1, k2, k3]; exact S.s, fun h => ?_⟩
    by_cases h8 : W.pc t (j + 1) = 678
    · have hpr := came_from W hj h8 (by decide) (by decide +kernel)
      rw [turn_preds.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have hln : W.ρ t j 2 = ln t := ln_num hj.le
      have h32 := ln_lt t
      obtain ⟨-, s2, -⟩ := hTj.p (been seat_doms.2.1 (by rcases hpr with h | h <;> rw [h] <;> decide))
      rcases hpr with h | h
      · have hb := (took_br hj h turn_tests.2.1 turn_tests.2.2).1 (by rw [h8]; decide)
        simp only [Term.eval, op_ne, op_mov, hln] at hb
        have e3 : W.ρ t (j + 1) 110243 = W.ρ t j 105127 := edge_far W hj h h8 rfl kept_edges.2.1 (by decide)
        rw [k1, k2, e3]
        exact ⟨fun h1 => absurd (ite_eq_right (by rw [h1]; simp)) hb, S.s (been seat_doms.2.1 (by rw [h]; decide))⟩
      · have hb := T.passed1 (i := j) (p := 677) (q := 656) (r := 491) (u := 678) hj.le h (by decide) (by rw [turn_preds.2.2.2.1]; decide) (by decide) turn_tests.2.1 turn_tests.2.2 (by decide)
        simp only [Term.eval, op_ne, op_mov, hln] at hb
        rw [k1, k2]
        refine ⟨fun _ => held677 hj hpj h h8, fun h1 h2 => ?_⟩
        rw [h1, h2] at hb; exact absurd hb (by decide)
    · have hin : 678 ≤ W.pc t j ∧ W.pc t j < 852 := by
        obtain ⟨m, g1, g2, g3⟩ := T.since_dom turn_doms.2 hi.le (show within _ (W.pc t (j + 1)) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 g1) with g4 | g4
        · have := g3 j g4 (by omega)
          simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
          change 679 ≤ W.pc t j ∧ W.pc t j < 852 at this; omega
        · subst g4; have g2 : W.pc t m = 678 := g2; omega
      rw [k1, k2, stays W hj (v := 110243) (by decide) all2 h8]
      exact S.r hin

/-- **What a pull puts at a place of the pool is the row that is listed at the place's turn.** -/
theorem At.listed {p x : Nat} (h : W.At p x) : ∃ R f e s, Seat (rowsOf C (rows k)) R p f ∧ R = cum (rowsOf C (rows k)) e + s ∧ e < 16 ∧ s < rowsOf C (rows k) e ∧ W.Listed e s x := by
  have TN := told_all_right W
  obtain ⟨t, i, hi, hp, h⟩ := h
  have hpc : W.pc t i = 573 ∨ W.pc t i = 845 := h.imp (·.1) (·.1)
  have hT := turns TN.toLanes i hi hp
  have hh := holds_rows i hi hp
  obtain ⟨_, _, A⟩ := add_at TN.toLanes hi hp hpc
  have hon : 0 < cnt (W.st t) 395 (i + 1) := by
    have := (W.way t).dom seat_doms.2.1 hi.le (show within _ (W.pc t i) = true by rcases hpc with h | h <;> rw [h] <;> decide) ((W.way t).pc_lt hi); rw [cnt_on]; omega
  have hone := holds_two hi (by omega) (show W.ρ t i 105120 ≤ 1 by have := (hT.p hon).2.1; omega)
  have fin : ∀ {R f x}, Seat (rowsOf C (rows k)) R p f → W.Nth (rowsOf C (rows k)) R x → ∃ R f e s, Seat (rowsOf C (rows k)) R p f ∧ R = cum (rowsOf C (rows k)) e + s ∧ e < 16 ∧ s < rowsOf C (rows k) e ∧ W.Listed e s x :=
    fun h1 ⟨e, h2, s, h3, h4, _, h5⟩ => ⟨_, _, e, s, h1, h4, by omega, h3, h5⟩
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact fin (hT.s hon hone (A.z h)) (hh.s hon hone (A.z h))
  · have g2 := hT.r (by omega)
    have g3 := hh.r (by omega)
    rcases (show ln t = 1 ∨ ln t = 0 by have := A.l; omega) with h0 | h0
    · exact fin (g2.1 (h0.trans hone.symm)) (g3.1 (h0.trans hone.symm))
    · exact fin (g2.2 hone h0) (g3.2 hone h0)
end World
end Lachesis.MegaMoe
