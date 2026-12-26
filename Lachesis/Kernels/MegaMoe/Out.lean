import Kernels.MegaMoe.SLast

/-! # The output's addresses -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem d5427 : domOk 5427 [(5428, 5873)] = true := by decide +kernel
theorem d5448 : domOk 5448 [(5449, 5873)] = true := by decide +kernel
theorem d5454 : domOk 5454 [(5455, 5872)] = true := by decide +kernel
theorem own5454 : ((List.range len).all fun q => !ownBy q 160416 || Nat.beq q 5454) = true := by decide +kernel

theorem out_room (W : World k d C) : k.Buffer (Arr.output.addr k) (4096 * rows k) ∧ Arr.output.addr k + 4096 * rows k ≤ 2 ^ 64 ∧ 16 ∣ Arr.output.addr k ∧ rows k ≤ 17280 := by
  have ht := congrArg (·[1]?) W.set.host.tensors
  simp only [List.getElem?_map, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  have ha : Arr.output.addr k = B.base := by unfold Arr.addr; rw [show Arr.nth .output = 1 from rfl, hB]; rfl
  have hm := List.mem_of_getElem? hB
  have h64 := fun A hA => (W.set.admits.below A hA).le
  have := h64 B hm
  have hs : B.size = 2 * 2048 * rows k := hs
  have hr := W.set.host.rows_
  refine ⟨⟨B, hm, by omega, by omega⟩, by omega, W.set.host.aligned .output, by omega⟩

/-- **The number of rows**, as every thread of the last part has it. -/
theorem rows_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5428 ≤ W.pc t i ∧ W.pc t i < 5873) : W.ρ t i 43516 = rows k := by
  have T := W.way t
  have hl : W.pc t i < len := by unfold len; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5427 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p5427 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 4945) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 5427) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 5427 0) = _
  rw [h6, h5]
  have hr := (out_room W).2.2.2
  change rows k / 256 ^ 0 % 256 ^ 4 = rows k
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hr (by decide))

/-- **The output's address**, likewise. -/
theorem out_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5449 ≤ W.pc t i ∧ W.pc t i < 5873) : W.ρ t i 43684 = Arr.output.addr k := by
  have T := W.way t
  have hl : W.pc t i < len := by unfold len; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5448 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p5448 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 4963) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 5448) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 5448 0) = _
  rw [h6, h5, W.set.host.output]
  obtain ⟨-, hr, -, hr'⟩ := out_room W
  have hr1 := W.set.host.rows_
  change Arr.output.addr k / 256 ^ 0 % 256 ^ 8 = _
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
                                                             omega)

theorem less_of {a b : Nat} (hb : b < 2 ^ 32) (h : ¬b % 2 ^ 32 ≤ a % 2 ^ 32) : a % 2 ^ 32 < b := by omega

/-- **A lane's rows are of the output's.** -/
theorem head5454 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5454) : W.ρ t i 160416 < rows k := by
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 160416 < rows k) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have hpr : W.pc t j = 5453 ∨ W.pc t j = 5871 := by
    have h : predT 5454 = [5453, 5871] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have hr := rows_at hj.le hpj (by omega)
  have hb : rows k < 2 ^ 32 := lt_of_le_of_lt (out_room W).2.2.2 (by decide)
  rcases hpr with h | h
  · have e := edge_far W hj h hq (edge_eq% 5453 5454) (v := 160416) (by find) (by decide)
    have c := passed_br (q := 5434) (r := 4949) (z := 5923) (c := (.binary (.setp .ge 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 148) (.unary .mov (.var 3))) (.var 43516))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    simp only [Term.eval, op_mov, op_add, op_mad, op_ge, hr] at c e
    rw [e]; have := less_of hb (ite01 c); rwa [Nat.mod_mod] at this
  · have e := edge_far W hj h hq (edge_eq% 5871 5454) (v := 160416) (by find) (by decide)
    have c := (took_br hj h (r := 5327) (q := 5454) (c := (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 160416) (.lit 1184)) (.var 43516))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_add, op_lt, hr] at c e
    have c := ite10 c
    rw [e]; rw [Nat.mod_mod, Nat.mod_eq_of_lt hb] at c; exact c

theorem row_out {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5454 < W.pc t i ∧ W.pc t i < 5872) : W.ρ t i 160416 < rows k := by
  have T := W.way t
  have hl : W.pc t i < len := by unfold len; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5454 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  rw [T.hold (H := 5454) (v := 160416) (fun q hq ho => by
      have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi fun m h4 h5 h6 => by have := h3 m h4 h5; rw [h6] at this; cases this]
  exact head5454 (by omega) (hp.mono h1.le) h2

/-- The eight stores of a row. -/
def outLs : List Nat := [5815, 5822, 5829, 5836, 5844, 5852, 5860, 5868]
def outT (n : Nat) : Term := let l := Term.binary (.shl 32) (.var 2) (.lit 3)
  .disp (.binary (.add 64) (.binary (.add 64) (.var 43684) (.binary (.mulWide 32 false) (.var 160416) (.lit 4096))) (.binary (.mulWide 32 false) (bif Nat.beq n 0 then l else .binary (.add 32) l (.lit (256 * n))) (.lit 2))) 64 0
theorem outs_ok : (outLs.zipIdx.all fun (p, n) => (gtaps (line p).2).all fun x => Nat.beq x.2 16 && (rd (bankAt p) x.1).any fun t => sameT (strip t) (outT n)) = true := by decide +kernel
theorem out_num {o r l n R : Nat} (h1 : o + 4096 * R ≤ 2 ^ 64) (h2 : r < R) (h3 : l < 32) (h4 : n < 8) (h5 : R ≤ 17280) (X : Nat) (hX : X = 8 * l + 256 * n) : ((((o + r % 2 ^ 32 * (4096 % 2 ^ 32)) % 2 ^ 64 + X % 2 ^ 32 * (2 % 2 ^ 32)) % 2 ^ 64 + 0) % 2 ^ 64) = o + 4096 * r + 16 * l + 512 * n := by
  subst hX; omega

theorem outs_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ outLs) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a w m, (W.st t i).val (env k d t) x.1 = some a ∧ x.2 = 16 ∧ a = Arr.output.addr k + 16 * m ∧ m < 256 * w ∧ w ≤ rows k := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have key : ∀ p ∈ outLs, 5454 < p ∧ p < 5872 := by decide
  have hr := key _ hc
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have h := List.all_eq_true.1 (List.all_eq_true.1 outs_ok (W.pc t i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hn)) x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h16, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have h3 := row_out hi.le hp hr
  have h4 := out_at hi.le hp ⟨by omega, by omega⟩
  obtain ⟨-, hB, -, hR⟩ := out_room W
  have h5 : W.ρ t i 2 < 32 := by rw [(fit hi.le hp (by omega)).1.base 2 rfl]; exact ln_lt t
  refine ⟨_, W.ρ t i 160416 + 1, 256 * W.ρ t i 160416 + W.ρ t i 2 + 32 * n, rd_ok N.win N.lt32 N.on.2 h1, h16, ?_, by omega, h3⟩
  have e : (outT n).eval (W.ρ t i) = Arr.output.addr k + 4096 * W.ρ t i 160416 + 16 * W.ρ t i 2 + 512 * n := by
    rw [outT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    by_cases h0 : n = 0
    · subst h0
      rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      simp only [Term.eval, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), h4]
      exact out_num (n := 0) hB h3 h5 (by decide) hR _ (by omega)
    · rw [show Nat.beq n 0 = false from by rw [beq_dec, decide_eq_false h0], Bool.cond_false]
      simp only [Term.eval, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), h4]
      exact out_num hB h3 h5 hn8 hR _ (by omega)
  rw [← strip_eval, sameT_eq h2, e]; omega

/-- **The stores of the last part lie in the output.** -/
theorem outs_elems (W : World k d C) {t : Thread k} {a w m : Nat} {xs : Nat} (h1 : a = Arr.output.addr k + 16 * m) (h2 : m < 256 * w) (h3 : w ≤ rows k) {z : Nat} (hz : z * xs = 16) : ∃ ls, (env k d t).elems (.sp .global) z xs a = some ls := by
  obtain ⟨hB, h64, ⟨q, hq⟩, -⟩ := out_room W
  have h4 : a + 16 ≤ Arr.output.addr k + 4096 * rows k := by omega
  have h5 : a % 16 = 0 := by omega
  obtain ⟨l, g1, -⟩ := W.set.allocAt hB (a := a) (al := 16) (by omega) h4 (by decide) h5
  simp only [Env.elems, W.set.global, hz, g1, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Option.isSome_iff_exists.1 (Front.mapM_isSome fun p hp => Front.mapM_isSome fun b hb => ?_)
  rw [List.mem_range] at hp hb
  have : p * z + b < 16 := by
    calc p * z + b < p * z + z := by omega
      _ = z * (p + 1) := by ring
      _ ≤ z * xs := Nat.mul_le_mul_left _ hp
      _ = 16 := hz
  obtain ⟨l, g2, -⟩ := W.set.allocAt hB (a := a + p * z + b) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
  rw [g2]; rfl
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.outs_elems
