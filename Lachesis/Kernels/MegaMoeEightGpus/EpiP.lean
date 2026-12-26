import Kernels.MegaMoeEightGpus.EpiR3
import Kernels.MegaMoeEightGpus.EpiG
import Kernels.MegaMoeEightGpus.EpiS

/-! # The epilogue's own accesses, line by line -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- Who comes to a line that stores. -/
theorem comes_ok : (useL.all fun x => tryAt x.1 (.lit 0) fun w _ l _ _ => Nat.ble 8 w && comes x.2.1 w l) = true := by decide +kernel
theorem aligned : ((List.range 8).all fun r => (List.range 8).all fun w => (List.range 32).all fun l => Nat.ble (row5 (8 + w) l r + 16) 229764 && Nat.ble (row6 (8 + w) l r + 16) 229764 && Nat.beq (plc 4 r (8 + w) l 0 % 16) 0 && Nat.ble (plc 4 r (8 + w) l 0 + 16) 229764) = true := by decide +kernel
/-- The stage of the accesses: a transposed store meets first. -/
def stg (kd : Nat) : Nat := bif Nat.beq kd 5 || Nat.beq kd 6 then 2 else 0

theorem comes_at {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Nat × Nat × Nat} (hx : x ∈ useL) (hpc : W.pc t i = x.1) : (8 ≤ wp t ∧ wp t < 16) ∧ comes x.2.1 (wp t) (ln t) = true ∧ 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by
  have h65 : x.1 < 6503 := by simpa using List.all_eq_true.1 (show (useL.all fun x => decide (x.1 < 6503)) = true by decide +kernel) x hx
  have h24 : 24 ≤ x.1 := by
    have := List.all_eq_true.1 ops_ok x hx
    unfold opOk at this; rw [Bool.and_eq_true] at this; exact Nat.le_of_ble_eq_true this.1
  have h := List.all_eq_true.1 comes_ok x hx
  rw [← hpc] at h h24 h65
  obtain ⟨σ, h1, -⟩ := tried hi hp ⟨h24, h65⟩ h
  rw [Bool.and_eq_true] at h1
  exact ⟨⟨Nat.le_of_ble_eq_true h1.1, W.wp_lt t⟩, h1.2, h24, h65⟩

/-- **What a line of the epilogue stores or loads of these bytes.** -/
theorem use_stg {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {p kd r : Nat} (hx : (p, kd, r) ∈ useL) (hpc : W.pc t i = p) (hkd : kd ≠ 7)
    (he : kd = 5 ∨ kd = 6 → ∃ (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ 2 ≤ j ∧ y ≠ .fail) :
    Stg W t i (stg kd) (num kd) (wid kd) (plc kd r (wp t) (ln t)) (puts kd) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have h := List.all_eq_true.1 ops_ok _ hx
  obtain ⟨hw, hco, h24⟩ := comes_at hi hp hx hpc
  have hnum := List.all_eq_true.1 uses_num _ hx
  rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hnum
  have hrn : r < lns kd := hnum.1
  have hln := ln_lt t
  have hs : smBytes = 229764 := rfl
  obtain ⟨w0, hw0⟩ : ∃ w0, wp t = 8 + w0 := ⟨wp t - 8, by omega⟩
  unfold opOk at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i a xs hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have hrn : r < 4 := hrn
    have S := st_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 227328 + 128 * wp t + 32 * r + 8 * ln t + 4 * 0 + 4 * 2 ≤ _; omega) (by rw [hm]; change (227328 + 128 * wp t + 32 * r + 8 * ln t + 4 * 0) % (4 * 2) = 0; omega) (by rw [hm])
    rw [hm] at S
    exact S
  · rename_i ds a hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have hrn : r < 4 := hrn
    have hxor : (wp t - 8) ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 227328 + 128 * (8 + ((wp t - 8) ^^^ 1)) + 32 * r + 8 * (ln t % 4) + 4 * 0 + 4 * 2 ≤ _; omega) (by rw [hm]; change (227328 + 128 * (8 + ((wp t - 8) ^^^ 1)) + 32 * r + 8 * (ln t % 4) + 4 * 0) % (4 * 2) = 0; omega) (by rw [hm])
    rw [hm] at S
    exact S
  · rename_i a xs hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have hrn : r < 8 := hrn
    have S := st_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 38912 + 64 * ((wp t - 8) / 4) + wp t % 4 / 2 + 4 * ln t + 16 * (r / 2) + 2 * (r % 2) + 1 * 1 ≤ _; omega) (by rw [hm]; exact Nat.mod_one _) (by rw [hm])
    rw [hm] at S
    obtain ⟨rc', ls, s1, s2, s3, s4, s5, s6⟩ := S.ex
    refine ⟨rc', ls, s1, s2, s3, s4, fun n hn => ?_, s6⟩
    obtain rfl : n = 0 := by change n < 1 at hn; omega
    exact s5 0 (by decide)
  · rename_i ds a hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 38912 + 64 * ((wp t - 8) / 4) + 2 * ln t + 2 * 1 ≤ _; omega) (by rw [hm]; change (38912 + 64 * ((wp t - 8) / 4) + 2 * ln t) % 2 = 0; omega) (by rw [hm])
    rw [hm] at S
    obtain ⟨rc', ls, s1, s2, s3, s4, s5, s6⟩ := S.ex
    refine ⟨rc', ls, s1, s2, s3, s4, fun n hn => ?_, s6⟩
    obtain rfl : n = 0 := by change n < 1 at hn; omega
    exact s5 0 (by decide)
  · rename_i ds a hl
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨hm, hD⟩, tm, h1, h2, h3⟩ := h
    have hm := Nat.eq_of_beq_eq_true hm
    have N := W.nx hr
    have ha := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact h1)
    rw [only_eval h2, World.held held2835 hi hp (by rw [hpc]; exact hD)] at ha
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 w0 (List.mem_range.2 (by omega))) (rk t) (List.mem_range.2 (rk_lt t))) (ln t) (List.mem_range.2 hln)
    rw [← hw0] at h4
    rw [Nat.eq_of_beq_eq_true h4] at ha
    have hrn : r < 4 := hrn
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 aligned r (List.mem_range.2 (by omega))) w0 (List.mem_range.2 (by omega))) (ln t) (List.mem_range.2 hln)
    rw [← hw0] at h5
    simp only [Bool.and_eq_true] at h5
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; exact Nat.le_of_ble_eq_true h5.2) (by rw [hm]; exact Nat.eq_of_beq_eq_true h5.1.2) (by rw [hm])
    rw [hm] at S
    exact S
  · rename_i a xs hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    obtain ⟨e, j, y, e1, e2, e3⟩ := he (.inl rfl)
    have S := stm_stg hr hv ((congrArg line hpc).trans hl) (.inl ⟨rfl, hm⟩) (ro := fun q => row5 (wp t) q r) (fun u i' u1 u2 u3 u4 u5 => by
      have := val u3 u4 (u5.trans hpc) (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
      rw [this, u2, show rk u = rk t by unfold rk; rw [u1], adr_def]; rfl) (fun q hq => by
        have h5 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 aligned r (List.mem_range.2 hrn)) w0 (List.mem_range.2 (by omega))) q (List.mem_range.2 hq)
        rw [← hw0] at h5
        simp only [Bool.and_eq_true] at h5
        exact Nat.le_of_ble_eq_true h5.1.1.1) e1 e2 e3
    rw [hm] at S
    exact S
  · rename_i a xs hl
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨hm, hD⟩, tm, h1, h2, h3⟩ := h
    have hm := Nat.eq_of_beq_eq_true hm
    obtain ⟨e, j, y, e1, e2, e3⟩ := he (.inr rfl)
    have hrn : r < 4 := hrn
    have S := stm_stg hr hv ((congrArg line hpc).trans hl) (.inr ⟨rfl, hm⟩) (ro := fun q => row6 (wp t) q r) (fun u i' u1 u2 u3 u4 u5 => by
      have N := W.nx (List.getElem?_eq_getElem u3)
      have ha := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st u i').pc = p from u5.trans hpc]; exact h1)
      rw [only_eval h2, World.held held2818 u3 u4 (by rw [u5, hpc]; exact hD)] at ha
      have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 w0 (List.mem_range.2 (by omega))) (rk u) (List.mem_range.2 (rk_lt u))) (ln u) (List.mem_range.2 (ln_lt u))
      rw [← hw0, ← u2] at h4
      rw [Nat.eq_of_beq_eq_true h4] at ha
      rw [ha, u2, show rk u = rk t by unfold rk; rw [u1], adr_def]; rfl) (fun q hq => by
        have h5 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 aligned r (List.mem_range.2 (by omega))) w0 (List.mem_range.2 (by omega))) q (List.mem_range.2 hq)
        rw [← hw0] at h5
        simp only [Bool.and_eq_true] at h5
        exact Nat.le_of_ble_eq_true h5.1.1.2) e1 e2 e3
    rw [hm] at S
    exact S
  · exact absurd rfl hkd
  · cases h
end Lachesis.MegaMoeEightGpus.Epi
