import Kernels.MegaMoe.Heads

/-! # The epilogue's copy of the scales, and the first clearing's addresses -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem in608 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i = 608) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a, (W.st t i).val (env k d t) x.1 = some a ∧ InLow k a x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 608).2).all fun x => Nat.beq x.2 4 && (rd (bankAt 608) x.1).any fun t => sameT (strip t) (.disp (.var 108960) 64 0)) = true) x (hc ▸ hx)
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨h3, h4⟩ := loop608 hi.le hp hc
  obtain ⟨-, h64, h16⟩ := buf_room W
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) x.1 = some tm from (congrArg (fun p => rd (bankAt p) x.1) hc).trans h1), ?_⟩
  rw [← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, hn]
  simp only [Term.eval, h4]
  refine ⟨?_, ?_, ?_, by decide⟩ <;> omega

/-- The bytes of scales that a lane copies: its count, the row in the block and the place in shared memory. -/
def At3590 (ρ : Valuation) : Prop := ρ 144546 ≤ 39 ∧ ρ 144544 = 120 * ((ρ 284 - 8) / 4) + ρ 144546 ∧ ρ 144545 = ρ 4 + 28672 + 80 * ((ρ 284 - 8) / 4) + 2 * ρ 144546

theorem At3590.first {ρ ρ' : Valuation} (hw : 8 ≤ ρ 284 ∧ ρ 284 < 16) (h4 : ρ 4 ≤ 2 ^ 24) (h2 : ρ 2 ≤ 39) (k2 : ρ' 284 = ρ 284) (k4 : ρ' 4 = ρ 4)
    (e0 : ρ' 144544 = ((ρ 284 + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 * 120 % 2 ^ 32 + ρ 2) % 2 ^ 32)
    (e1 : ρ' 144545 = ((((ρ 284 + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 * 80 + ρ 2 * 2 ^ 1 % 2 ^ 32) % 2 ^ 32 + ofInt 64 (↑(ρ 4) + 1024)) % 2 ^ 32 + 27648) % 2 ^ 32) (e2 : ρ' 144546 = ρ 2) : At3590 ρ' := by
  have e3 : (ρ 284 + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 = (ρ 284 - 8) / 4 := by omega
  rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl, ofInt_add] at e1
  rw [e3] at e0 e1
  unfold At3590; rw [k2, k4, e2]
  have : (ρ 284 - 8) / 4 ≤ 1 := by omega
  generalize (ρ 284 - 8) / 4 = q at *
  refine ⟨h2, by omega, by omega⟩
theorem At3590.next {ρ ρ' : Valuation} (h : At3590 ρ) (hw : 8 ≤ ρ 284 ∧ ρ 284 < 16) (h4 : ρ 4 ≤ 2 ^ 24) (c : ρ 144546 % 2 ^ 32 < 8 % 2 ^ 32) (k2 : ρ' 284 = ρ 284) (k4 : ρ' 4 = ρ 4)
    (e0 : ρ' 144544 = (ρ 144544 + 32) % 2 ^ 32) (e1 : ρ' 144545 = (ρ 144545 + 64) % 2 ^ 32) (e2 : ρ' 144546 = (ρ 144546 + 32) % 2 ^ 32) : At3590 ρ' := by
  obtain ⟨g1, g2, g3⟩ := h
  unfold At3590; rw [k2, k4, e0, e1, e2, g2, g3]
  have : (ρ 284 - 8) / 4 ≤ 1 := by omega
  generalize (ρ 284 - 8) / 4 = q at *
  refine ⟨by omega, by omega, by omega⟩

theorem late_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2836 ≤ W.pc t i ∧ W.pc t i < 5396) : 8 ≤ wp t ∧ wp t < 16 := by
  refine ⟨?_, W.wp_lt t⟩
  have h5 := role hi hp (by omega)
  have h6 := List.all_eq_true.1 late_role _ (List.mem_range'_1.2 ⟨h.1, by omega⟩)
  rw [Nat.beq_eq] at h6
  by_contra h7
  have h8 : (roleAt (W.pc t i) % 2 ^ 16).testBit (2 * wp t + rk t) = true := by rw [Nat.testBit_mod_two_pow, h5]; have := rk_lt t; simp; omega
  rw [h6, Nat.zero_testBit] at h8; cases h8

theorem loop3590 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3590) : At3590 (W.ρ t i) := by
  refine head_inv W (R := fun i => W.Past t i → At3590 (W.ρ t i)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 3589 ∨ W.pc t j = 3611 := by
    have h : predT 3590 = [3589, 3611] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have h24 : 24 ≤ W.pc t j := by omega
  have hf := (fit hj.le hpj h24).1
  have hw : 8 ≤ W.ρ t j 284 ∧ W.ρ t j 284 < 16 := by
    rw [hf.base 284 rfl]
    exact late_warp hj hpj (by omega)
  have h4 : W.ρ t j 4 ≤ 2 ^ 24 := by rw [hf.base 4 rfl]; change rk t * 2 ^ 24 ≤ _; have := rk_lt t; omega
  have k2 := keep_ans W hj (v := 284) (by decide) (.inl (by unfold ans; omega))
  have k4 := keep_ans W hj (v := 4) (by decide) (.inl (by unfold ans; omega))
  rcases hpr with h | h
  · have e0 := edge_far W hj h hq (edge_eq% 3589 3590) (v := 144544) (by find) (by decide)
    have e1 := edge_far W hj h hq (edge_eq% 3589 3590) (v := 144545) (by find) (by decide)
    have e2 := edge_far W hj h hq (edge_eq% 3589 3590) (v := 144546) (by find) (by decide)
    have c := (took_br hj h (r := 3004) (q := 3625) (c := (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 39))) (by decide +kernel) (by decide +kernel)).2 (by rw [hq]; decide)
    have h2 : W.ρ t j 2 ≤ 39 := by rw [hf.base 2 rfl]; have := ln_lt t; change ln t ≤ 39; omega
    simp only [Term.eval, op_mov, op_add, op_mul, op_mad, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e0 e1 e2
    exact At3590.first hw h4 h2 k2 k4 e0 e1 e2
  · obtain ⟨m, st⟩ := at_head W (q := 3590) hj.le h (by decide) (by decide +kernel) (by decide)
    have hA := ih (j - (3611 - 3590)) (Nat.sub_le ..) m (hpj.mono (Nat.sub_le ..))
    have hA : At3590 (W.ρ t j) := by unfold At3590 at hA ⊢; rw [st 144544 (by decide), st 144545 (by decide), st 144546 (by decide), st 284 (by decide), st 4 (by decide)]; exact hA
    have e0 := edge_far W hj h hq (edge_eq% 3611 3590) (v := 144544) (by find) (by decide)
    have e1 := edge_far W hj h hq (edge_eq% 3611 3590) (v := 144545) (by find) (by decide)
    have e2 := edge_far W hj h hq (edge_eq% 3611 3590) (v := 144546) (by find) (by decide)
    have c := (took_br hj h (r := 3024) (q := 3590) (c := (.binary (.setp .lt 32 false) (.var 144546) (.lit 8))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_add, op_lt] at e0 e1 e2 c
    exact hA.next hw h4 (ite10 c) k2 k4 e0 e1 e2
end Lachesis.MegaMoe
