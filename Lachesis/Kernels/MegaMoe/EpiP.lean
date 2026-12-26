import Kernels.MegaMoe.EpiW4
import Kernels.MegaMoe.EpiG

/-! # The epilogue's own accesses, line by line -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- Who comes to a line that stores. -/
theorem comes_ok : (useL.all fun x => tryAt x.1 (.lit 0) fun w _ l _ _ => Nat.ble 8 w && comes x.2.1 w l) = true := by decide +kernel
theorem aligned : ((List.range 10).all fun r => (List.range 8).all fun w => (List.range 32).all fun l => Nat.ble (row5 (8 + w) l r + 16) 205940 && Nat.ble (row6 (8 + w) l r + 16) 205940 && Nat.beq (plc 4 r (8 + w) l 0 0 % 16) 0 && Nat.ble (plc 4 r (8 + w) l 0 0 + 16) 205940) = true := by decide +kernel
/-- The stage of the accesses: a transposed store meets first. -/
def stg (kd : Nat) : Nat := bif Nat.beq kd 5 || Nat.beq kd 6 then 2 else 0

theorem sca_at (TN : Totals W N) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hb : W.pc t i ∈ [3598, 4234, 4873]) {ds : List Nat} {a : Src Nat} (hl : line (W.pc t i) = (none, .ld .weak (.sp .shared) 2 ds a)) (hd : ds.length = 1) : ∃ x < 40, (W.st t i).val (env k d t) a = some (sa (rk t) (27648 + 80 * ((wp t - 8) / 4) + 2 * x)) := by
  have hx : (⟨a, 2, false, false⟩ : Tp) ∈ taps (line (W.pc t i)).2 := by rw [hl]; simp only [taps, hd]; exact .head _
  have hg := owed_all TN t i hi.le hp
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr : 2836 ≤ W.pc t i ∧ W.pc t i < 5396 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  have hf := (fit hi.le hp (by omega)).1
  have e284 : W.ρ t i 284 = wp t := hf.base 284 rfl
  have hw : 8 ≤ W.ρ t i 284 ∧ W.ρ t i 284 < 16 := by rw [e284]; exact late_warp hi hp hr
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hf.base 4 rfl]; rfl
  obtain ⟨g1, -⟩ := World.wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hs := starts_ok W t
  have fin : ∀ {tm : Term} {x : Nat}, rd (bankAt (W.pc t i)) a = some tm → tm.eval (W.ρ t i) = rk t * 2 ^ 24 + 1024 + (27648 + 80 * ((W.ρ t i 284 - 8) / 4) + 2 * x) → x ≤ 39 → ∃ x < 40, (W.st t i).val (env k d t) a = some (sa (rk t) (27648 + 80 * ((wp t - 8) / 4) + 2 * x)) := fun {tm x} h1 h2 h3 =>
    ⟨x, by omega, by rw [rd_ok N.win N.lt32 N.on.2 h1, h2, e284]; rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h
  · have h5 := List.all_eq_true.1 s3598_ok _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    obtain ⟨m, st⟩ := at_head W (q := 3590) hi.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨a1, a2, a3⟩ := loop3590 (i := i - (3598 - 3590)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 144545 (.inl (by decide)), ← st 144546 (.inl (by decide)), ← st 284 (.inr (by decide)), ← st 4 (.inr (by decide)), h4] at a3
    rw [← st 144546 (.inl (by decide))] at a1
    refine fin (x := W.ρ t i 144546) (by rw [h]; exact h1) ?_ a1
    have := rk_lt t
    rw [← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, a3]; omega
  · have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4234, 148384) (by find)) _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 148384 ≤ 39 := (inIv_zero hs (g1 (148384, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    exact fin (by rw [h]; exact h1) (by rw [← strip_eval, sameT_eq h2]; exact sca_eval hw (rk_lt t) h4 h3) h3
  · have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4873, 152224) (by find)) _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 152224 ≤ 39 := (inIv_zero hs (g1 (152224, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    exact fin (by rw [h]; exact h1) (by rw [← strip_eval, sameT_eq h2]; exact sca_eval hw (rk_lt t) h4 h3) h3

theorem comes_at {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Nat × Nat × Nat} (hx : x ∈ useL) (hpc : W.pc t i = x.1) : (8 ≤ wp t ∧ wp t < 16) ∧ comes x.2.1 (wp t) (ln t) = true ∧ 24 ≤ W.pc t i := by
  have h24 : 24 ≤ x.1 := by
    have := List.all_eq_true.1 ops_ok x hx
    unfold opOk at this; rw [Bool.and_eq_true] at this; exact Nat.le_of_ble_eq_true this.1
  have h := List.all_eq_true.1 comes_ok x hx
  rw [← hpc] at h h24
  obtain ⟨σ, h1, -⟩ := tried hi hp h24 h
  rw [Bool.and_eq_true] at h1
  exact ⟨⟨Nat.le_of_ble_eq_true h1.1, W.wp_lt t⟩, h1.2, h24⟩

/-- **What a line of the epilogue stores or loads of these bytes.** -/
theorem use_stg (TN : Totals W N) {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {p kd r : Nat} (hx : (p, kd, r) ∈ useL) (hpc : W.pc t i = p) (hkd : kd ≠ 7)
    (he : kd = 5 ∨ kd = 6 → ∃ (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ 2 ≤ j ∧ y ≠ .fail) :
    ∃ x < 40, (kd ≠ 3 → x = 0) ∧ Stg W t i (stg kd) (num kd) (wid kd) (plc kd r (wp t) (ln t) x) (puts kd) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have h := List.all_eq_true.1 ops_ok _ hx
  obtain ⟨hw, hco, h24⟩ := comes_at hi hp hx hpc
  have hnum := List.all_eq_true.1 uses_num _ hx
  rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hnum
  have hrn : r < lns kd := hnum.1
  have hln := ln_lt t
  have hs : smBytes = 205940 := rfl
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
    have hrn : r < 5 := hrn
    have S := st_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 203008 + 160 * wp t + 32 * r + 8 * ln t + 4 * 0 + 4 * 2 ≤ _; omega) (by rw [hm]; change (203008 + 160 * wp t + 32 * r + 8 * ln t + 4 * 0) % (4 * 2) = 0; omega) (by rw [hm])
    rw [hm] at S
    exact ⟨0, by decide, fun _ => rfl, S⟩
  · rename_i ds a hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have hrn : r < 5 := hrn
    have hxor : (wp t - 8) ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 203008 + 160 * (8 + ((wp t - 8) ^^^ 1)) + 32 * r + 8 * (ln t % 4) + 4 * 0 + 4 * 2 ≤ _; omega) (by rw [hm]; change (203008 + 160 * (8 + ((wp t - 8) ^^^ 1)) + 32 * r + 8 * (ln t % 4) + 4 * 0) % (4 * 2) = 0; omega) (by rw [hm])
    rw [hm] at S
    exact ⟨0, by decide, fun _ => rfl, S⟩
  · rename_i a xs hl
    rw [Bool.and_eq_true] at h
    have hm := Nat.eq_of_beq_eq_true h.1
    have ha := val hi hp hpc (hpc ▸ h24) _ _ h.2 (fun _ => rfl)
    have hrn : r < 10 := hrn
    have S := st_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; change 27648 + 80 * ((wp t - 8) / 4) + wp t % 4 / 2 + 4 * ln t + 16 * (r / 2) + 2 * (r % 2) + 1 * 1 ≤ _; omega) (by rw [hm]; exact Nat.mod_one _) (by rw [hm])
    rw [hm] at S
    refine ⟨0, by decide, fun _ => rfl, ?_⟩
    obtain ⟨rc', ls, s1, s2, s3, s4, s5, s6⟩ := S.ex
    refine ⟨rc', ls, s1, s2, s3, s4, fun n hn => ?_, s6⟩
    obtain rfl : n = 0 := by change n < 1 at hn; omega
    exact s5 0 (by decide)
  · rename_i ds a hl
    have hm := Nat.eq_of_beq_eq_true h
    have hmem : W.pc t i ∈ [3598, 4234, 4873] := by
      rw [hpc]
      have : (useL.all fun x => !Nat.beq x.2.1 3 || inB [3598, 4234, 4873] x.1) = true := by decide +kernel
      have := List.all_eq_true.1 this _ hx
      exact inB_iff.1 (by simpa using this)
    obtain ⟨x, hx40, ha⟩ := sca_at TN hi hp hmem ((congrArg line hpc).trans hl) hm
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm])
    rw [hm] at S
    refine ⟨x, hx40, fun h => absurd rfl h, ?_⟩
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
    rw [only_eval h2, held held2835 hi hp (by rw [hpc]; exact hD)] at ha
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 w0 (List.mem_range.2 (by omega))) (rk t) (List.mem_range.2 (rk_lt t))) (ln t) (List.mem_range.2 hln)
    rw [← hw0] at h4
    rw [Nat.eq_of_beq_eq_true h4] at ha
    have hrn : r < 5 := hrn
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 aligned r (List.mem_range.2 (by omega))) w0 (List.mem_range.2 (by omega))) (ln t) (List.mem_range.2 hln)
    rw [← hw0] at h5
    simp only [Bool.and_eq_true] at h5
    have S := ld_stg hr hv ((congrArg line hpc).trans hl) ha (by decide) (by omega) (by rw [hm]; exact Nat.le_of_ble_eq_true h5.2) (by rw [hm]; exact Nat.eq_of_beq_eq_true h5.1.2) (by rw [hm])
    rw [hm] at S
    exact ⟨0, by decide, fun _ => rfl, S⟩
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
    exact ⟨0, by decide, fun _ => rfl, S⟩
  · rename_i a xs hl
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨hm, hD⟩, tm, h1, h2, h3⟩ := h
    have hm := Nat.eq_of_beq_eq_true hm
    obtain ⟨e, j, y, e1, e2, e3⟩ := he (.inr rfl)
    have hrn : r < 5 := hrn
    have S := stm_stg hr hv ((congrArg line hpc).trans hl) (.inr ⟨rfl, hm⟩) (ro := fun q => row6 (wp t) q r) (fun u i' u1 u2 u3 u4 u5 => by
      have N := W.nx (List.getElem?_eq_getElem u3)
      have ha := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st u i').pc = p from u5.trans hpc]; exact h1)
      rw [only_eval h2, held held2818 u3 u4 (by rw [u5, hpc]; exact hD)] at ha
      have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 w0 (List.mem_range.2 (by omega))) (rk u) (List.mem_range.2 (rk_lt u))) (ln u) (List.mem_range.2 (ln_lt u))
      rw [← hw0, ← u2] at h4
      rw [Nat.eq_of_beq_eq_true h4] at ha
      rw [ha, u2, show rk u = rk t by unfold rk; rw [u1], adr_def]; rfl) (fun q hq => by
        have h5 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 aligned r (List.mem_range.2 (by omega))) w0 (List.mem_range.2 (by omega))) q (List.mem_range.2 hq)
        rw [← hw0] at h5
        simp only [Bool.and_eq_true] at h5
        exact Nat.le_of_ble_eq_true h5.1.1.2) e1 e2 e3
    rw [hm] at S
    exact ⟨0, by decide, fun _ => rfl, S⟩
  · exact absurd rfl hkd
  · cases h
end Lachesis.MegaMoe.Epi
