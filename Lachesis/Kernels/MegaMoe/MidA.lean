import Kernels.MegaMoe.MidT
import Kernels.MegaMoe.PoolW
import Kernels.MegaMoe.PoolA

/-! # Who touches the numbers between the products, their scales, and the results -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- **A line's own operand reaches these bytes only at the stores of scales and of results.** -/
theorem mid_who (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (ho : v + j = bufA k + o) (hR : Midway o) : W.pc t i ∈ midLs := by
  by_contra hmem
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hok := mid_lines N0.lt
  change midOk (W.pc t i) = true at hok
  unfold midOk at hok
  simp only [Bool.or_eq_true] at hok
  have low : v + y.2 ≤ bufA k + 22246144 → False := fun h => by unfold Midway at hR; omega
  rcases hok with (((((hc | hc) | hc) | hc) | hc) | hc) | hc
  · rw [List.isEmpty_iff] at hc; rw [hc] at hy; cases hy
  · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    rcases byHand_all _ h1 with h | h | h | h | h | h | h | ⟨⟨p', v', c, o', two⟩, h3, h4⟩
    · exact hmem (List.mem_append_right _ h)
    · -- the table of rows
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := line335
      rw [h, a1, List.mem_singleton] at hy; subst hy
      have T := W.way t
      have c1 := T.passed1 (i := i) (p := 335) (q := 322) (r := 230) (u := 336) hi.le h (by decide) a7 (by decide) a3 a4 (by decide)
      have c2 := T.passed1 (i := i) (p := 335) (q := 328) (r := 235) (u := 336) hi.le h (by decide) (a7.trans (by decide)) (by decide) a5 a6 (by decide)
      simp only [Term.eval, op_gt] at c1 c2
      have hv' := rd_ok N0.win N0.lt32 N0.on.2 (a := .disp 240 64 0) (by rw [show (W.st t i).pc = 335 from h]; exact a2)
      rw [hv, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv'
      have hW := (wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W i hi.le hp)).1
      have h0 : W.ρ t i 2596 = 0 := by
        obtain ⟨z, e, -, g, -⟩ := hW (2596, ⟨0, 0, 0, 4294967296, 0⟩) (List.mem_append_right _ (by simp [plainG]))
        have e : W.ρ t i 2596 = 0 + z := e
        have g : z ≤ 0 := g
        omega
      have h32 : W.ρ t i 2660 ≤ 4294967295 := by
        obtain ⟨z, e, -, g, -⟩ := hW (2660, ⟨0, 0, 4294967295, 1, 0⟩) (List.mem_append_right _ (by simp [plainG]))
        have e : W.ρ t i 2660 = 0 + z := e
        have g : z ≤ 4294967295 := g
        omega
      simp only [Term.eval, op_add, op_mad, op_wide32, buf hi.le hp (by rw [h]; decide) N0.lt, h0] at hv'
      have e := Option.some.inj hv'
      have := num335 (e := W.ρ t i 2660) (n := W.ρ t i 2708) h64 (by by_contra hx; rw [ite_eq_left (by omega)] at c1; cases c1) (by by_contra hx; rw [ite_eq_left (by omega)] at c2; cases c2) hj (by rw [← e]; exact ho)
      unfold Midway at hR; omega
    · obtain ⟨a, g1, g2⟩ := in608 hi hp h hy
      rw [hv] at g1; cases g1; exact low g2.2.1
    · have h3 := List.all_eq_true.1 line663a y (h ▸ hy)
      rw [Bool.and_eq_true, Nat.beq_eq] at h3
      obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 h3.2
      obtain ⟨e, he, s, hs, hadr⟩ := poll663 TN hi hp h
      have hNe := TN.each e (by omega)
      have e1 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some tm from (congrArg (fun p => rd (bankAt p) y.1) h).trans h5)
      rw [hv, sameT_eq h6, hadr] at e1
      have e1 := Option.some.inj e1
      have h9 := h3.1
      exact low (by omega)
    · obtain ⟨e1, e2⟩ := at5473 hi hp h y hy
      rw [hv] at e1; cases e1; exact low (by omega)
    · obtain ⟨a, g1, g2⟩ := rows_in hi hp h hy
      rw [hv] at g1; cases g1; exact low g2.2.1
    · obtain ⟨a, w, m, g1, g2, g3, g4, g5⟩ := outs_in hi hp h hy
      rw [hv] at g1; cases g1
      exact out_apart (o := o) W g4 g5 (hj.trans_eq g2) (by unfold Midway at hR; omega) (by rw [← g3]; exact ho)
    · obtain ⟨a, g1, g2⟩ := clears_in hi hp (v := v') (c := c) (o := o') (two := two) (h4 ▸ h3) hy
      rw [hv] at g1; cases g1; exact low g2.2.1
  · rw [Nat.beq_eq] at hc
    obtain ⟨e, he, e1, e2⟩ := at627 hi hp hc hy
    rw [hv] at e1; cases e1; exact (low (by omega)).elim
  · rw [Nat.beq_eq] at hc
    obtain ⟨u, j', -, -, -, -, -, -, h1, -, h2⟩ := scale_put hi hp (.inl hc)
    obtain ⟨h3, h4⟩ := h2 y hy
    rw [hv] at h4
    have := Option.some.inj h4
    have := scr_lt (Nat.mod_lt (plc W u j') (show 0 < 240 by decide))
    unfold Midway at hR; omega
  · rw [Nat.beq_eq] at hc
    have hb : W.ρ t i 23468 ≤ 87 := by
      obtain ⟨n, -, -, h, -⟩ := Epi.epi_job TN hi hp (.inl (by rw [hc]; decide))
      exact h
    obtain ⟨z, h1, h2, -⟩ := load_at hi hp (.inl (by rw [hc]; decide)) hb
    obtain ⟨h3, h4⟩ := h2 (by rw [hc]; decide) y hy
    rw [hv] at h4
    have := Option.some.inj h4
    unfold Midway at hR; omega
  · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2; exact hmem (by rw [h2]; exact h1)
  · rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.or_eq_true] at hc
    have K := known_at hi hp (owed_all TN t i hi.le hp) hc.1
    have hs := starts_ok W t
    rcases hc.2 with hd | hc2
    · obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 hd
      rw [blt_dec, decide_eq_true_eq] at h4
      obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
      have := K.cons hs (pos := false) (by simp [K.past c0 h5]) c h6
      have h7 := this.1.trans this.2
      omega
    · have h2 := List.all_eq_true.1 hc2 y hy
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
      obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h2.2
      obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
      have hv' := rd_ok N0.win N0.lt32 N0.on.2 g1
      rw [hv] at hv'
      have hv' := Option.some.inj hv'
      have h16 := h2.1
      have fin : ∀ {lo hi' : Nat}, r.le ⟨1, lo, hi' - y.2, 1, 0⟩ = true → y.2 ≤ hi' → lo ≤ o ∧ o < hi' := fun {lo hi'} g hh => by
        obtain ⟨z, z1, z2, z3, -⟩ := le_ok (K.at_ hs (by simp) g3) g
        rw [starts_one, ← hv'] at z1
        have z2 : lo ≤ z := z2
        have z3 : z ≤ hi' - y.2 := z3
        omega
      have := fin (lo := 0) (hi' := 246465792) g4 (by omega)
      unfold Midway at hR; omega
end World
end Lachesis.MegaMoe
