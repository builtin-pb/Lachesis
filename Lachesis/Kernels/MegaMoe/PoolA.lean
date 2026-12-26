import Kernels.MegaMoe.PoolV
import Kernels.MegaMoe.Short4

/-! # Where these lines store, and what they load -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

def plcT (v : Nat) : Term := .binary (.sub 32) (.var v) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 1665926709)) (.lit 13)) (.lit 21120))
def wtT (z : Term) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) z (.lit 4))) 64 246381312
def owT (z : Term) (o : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) z (.lit 12))) 64 (o : Int)
/-- What is left of a number by 88, 240 times: a block's first place. -/
def b240 (m : Bool) : Term := .binary (.mulLo 32) (bif m then .binary (.sub 32) (.var 23468) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 23468) (.lit 3123612579)) (.lit 6)) (.lit 88)) else .var 23468) (.lit 240)
/-- The half of a block that a warp has, in rows; and a lane's row in it. -/
def hfT : Term := .binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)) (.lit 120)
def wtRow (c : Nat) : Term := let z := Term.binary (.add 32) (.binary (.add 32) hfT (.var 2)) (b240 true); bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)
def owRow (c : Nat) : Term := let z := Term.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.binary (.and 32) (.var 284) (.lit 3)) (.lit 1)) (.binary (.shr 32 false) (.var 2) (.lit 4))) hfT
  .binary (.add 32) (bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)) (b240 false)
def tapIs (p : Nat) (t : Term) : Bool := (gtaps (line p).2).all fun x => Nat.beq x.2 4 && (rd (bankAt p) x.1).any fun u => sameT (strip u) t
theorem taps_st : tapIs 506 (wtT (plcT 105125)) = true ∧ tapIs 773 (wtT (plcT 110241)) = true ∧ (owSt.all fun (p, o) => tapIs p (owT (.var (bif Nat.blt p 575 then 105125 else 110241)) (155357952 + o))) = true := by decide +kernel
theorem taps_ld : ([(2990, 0), (3338, 32), (3895, 64), (4438, 96)].all fun (p, c) => tapIs p (wtT (wtRow c))) = true ∧ (owLd.all fun (p, c) => tapIs p (owT (owRow c) 155357956)) = true := by decide +kernel
theorem tap_at {t : Thread k} {i p : Nat} {tm : Term} (ok : tapIs p tm = true) (hi : i < (W.runs t).length) (hpc : W.pc t i = p) : ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (tm.eval (W.ρ t i)) := fun y hy => by
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 ok y (hpc ▸ hy)
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨u, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  exact ⟨h.1, by rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some u by rw [show (W.st t i).pc = p from hpc]; exact h1), ← strip_eval, sameT_eq h2]⟩

theorem plcT_eval {ρ : Valuation} {v r : Nat} (hv : ρ v = r) (h : r ≤ 21119) : (plcT v).eval ρ = r := by
  have e1 : AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [r, 1665926709], 13] = 0 := by
    rw [op_hi, op_shr _ _ _ (show 13 ≤ 32 by decide) (show 13 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 1665926709 < 2 ^ 32 by decide)]
    have h1 : r * 1665926709 / 2 ^ 32 < 8192 := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.div_eq_of_lt h1
  simp only [plcT, Term.eval, hv]
  rw [e1, op_mul, op_sub _ _ _ (by omega)]; omega
theorem wtT_eval {ρ : Valuation} {z : Term} {r B : Nat} (hz : z.eval ρ = r) (h : r ≤ 21119) (hb : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) : (wtT z).eval ρ = B + 246381312 + 4 * r := by
  rw [wtT, show (246381312 : Int) = ((246381312 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, hz, hb, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]; omega
theorem owT_eval {ρ : Valuation} {z : Term} {r B o : Nat} (hz : z.eval ρ = r) (h : r ≤ 21119) (hb : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) (ho : o < 192314112) : (owT z o).eval ρ = B + o + 12 * r := by
  rw [owT, disp_eval]
  simp only [Term.eval, hz, hb, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]; omega
theorem b240_eval {ρ : Valuation} {b : Nat} (m : Bool) (hb : ρ 23468 = b) (h : b ≤ 87) : (b240 m).eval ρ = 240 * b := by
  cases m with
  | true =>
    have h1 : (restT 23468).eval ρ = b := (rest_eval (by omega)).trans (by rw [hb]; omega)
    change AluOp.apply (.mulLo 32) [(restT 23468).eval ρ, 240] = _
    rw [h1, op_mul]; omega
  | false => simp only [b240, Bool.cond_false, Term.eval, hb, op_mul]; omega
theorem hf_num : ∀ w < 16, 8 ≤ w → (((w + 4294967288) % 2 ^ 32 % 2 ^ 32 / 2 ^ 2) * 120) % 2 ^ 32 = 120 * ((w - 8) / 4) := by decide
theorem hfT_eval {ρ : Valuation} {w : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) : hfT.eval ρ = 120 * ((w - 8) / 4) := by
  simp only [hfT, Term.eval, hw, op_add, op_mul, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]
  exact hf_num w h.2 h.1
theorem wtRow_eval {ρ : Valuation} {w l b c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h32 : l < 32) (hb : ρ 23468 = b) (h87 : b ≤ 87) (hc : c ≤ 96) : (wtRow c).eval ρ = 240 * b + (120 * ((w - 8) / 4) + l + c) := by
  unfold wtRow
  cases h0 : Nat.beq c 0 with
  | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, hfT_eval hw h, b240_eval true hb h87, hl, op_add]; omega
  | false => simp only [Bool.cond_false, Term.eval, hfT_eval hw h, b240_eval true hb h87, hl, op_add]; omega
theorem and_3 : ∀ w < 16, ((w &&& 3) % 2 ^ 32 * 2 ^ 1) % 2 ^ 32 = 2 * (w % 4) := by decide
theorem owRow_eval {ρ : Valuation} {w l b c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h32 : l < 32) (hb : ρ 23468 = b) (h87 : b ≤ 87) (hc : c ≤ 112) : (owRow c).eval ρ = 240 * b + (120 * ((w - 8) / 4) + (2 * (w % 4) + l / 16) + c) := by
  have e1 : AluOp.apply (.shl 32) [AluOp.apply (.and 32) [w, 3], 1] = 2 * (w % 4) := by rw [op_shl _ _ _ (by decide) (by decide), op_and]; exact and_3 w h.2
  have e2 : AluOp.apply (.shr 32 false) [l, 4] = l / 16 := by rw [op_shr _ _ _ (by decide) (by decide)]; omega
  unfold owRow
  cases h0 : Nat.beq c 0 with
  | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, hfT_eval hw h, b240_eval false hb h87, hl, hw, e1, e2, op_add]; omega
  | false => simp only [Bool.cond_false, Term.eval, hfT_eval hw h, b240_eval false hb h87, hl, hw, e1, e2, op_add]; omega

theorem lanes_st : line 499 = (some (379, true), .bra 512) ∧ look (bankAt 499) 379 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0)) ∧ (line 766 = (some (583, true), .bra 779) ∧ look (bankAt 766) 583 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1))) ∧
    (∀ p ∈ [506, 509, 510, 511], headOf p ≤ 499) ∧ ∀ p ∈ [773, 776, 777, 778], headOf p ≤ 766 := by decide +kernel
theorem last_row : ∃ r, line 4434 = (some (r, true), .bra 4439) ∧ look (bankAt 4434) r = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 96)) (.lit 119)) ∧ headOf 4438 ≤ 4434 := ⟨3924, by decide +kernel⟩

namespace World
/-- **Where a row's weight and origin are stored**: at the place that the lane itself tells. -/
theorem plain_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ wtSt ∨ ∃ o, (W.pc t i, o) ∈ owSt) :
    W.TellsAt t i ∧ plc W t i ≤ 21119 ∧ (W.pc t i ∈ wtSt → ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 246381312 + 4 * plc W t i)) ∧
      ∀ o, (W.pc t i, o) ∈ owSt → ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 155357952 + 12 * plc W t i + o) := by
  have T := W.way t
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h64, -⟩ := buf_room W
  have h32 := ln_lt t
  have hln : W.ρ t i 2 = ln t := ln_num hi.le
  have hin : W.pc t i ∈ [506, 509, 510, 511] ∨ W.pc t i ∈ [773, 776, 777, 778] := by
    rcases hpc with h | ⟨o, h⟩
    · simp only [wtSt, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto
    · simp only [owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢; omega
  obtain ⟨l1, l2, ⟨l3, l4⟩, l5, l6⟩ := lanes_st
  have hrg : 500 ≤ W.pc t i ∧ W.pc t i < 512 ∨ 767 ≤ W.pc t i ∧ W.pc t i < 779 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hin; omega
  have hbf := buf hi.le hp (by omega) Nx.lt
  have av : ∀ p, ans p 8 ≤ 100000 ∨ len ≤ p := fun p => by unfold ans len; omega
  have htell : W.TellsAt t i := by
    rcases hin with h | h
    · refine .inl ⟨?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · have hb := T.passed1 (i := i) (p := W.pc t i) (q := 499) (r := 379) (u := 512) hi.le rfl (T.pc_lt hi) (l5 _ h) (by omega) l1 l2 (by simp only [Term.avoids, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; exact ⟨.inl (by unfold ans; decide), trivial⟩)
        simp only [Term.eval, op_ne, op_mov, hln] at hb
        by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
    · refine .inr ⟨?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · have hb := T.passed1 (i := i) (p := W.pc t i) (q := 766) (r := 583) (u := 779) hi.le rfl (T.pc_lt hi) (l6 _ h) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega) l3 l4 (by simp only [Term.avoids, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; exact ⟨.inl (by unfold ans; decide), trivial⟩)
        simp only [Term.eval, op_gt, op_mov, hln] at hb
        by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
  have hlow : plc W t i ≤ 21119 := by unfold plc; split <;> [exact (pool_low i hi.le).1; exact (pool_low i hi.le).2]
  obtain ⟨t1, t2, t3⟩ := taps_st
  refine ⟨htell, hlow, fun h y hy => ?_, fun o h y hy => ?_⟩
  · simp only [wtSt, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · obtain ⟨a1, a2⟩ := tap_at t1 hi h y hy
      have e : W.ρ t i 105125 = plc W t i := by unfold plc; rw [h]; rfl
      exact ⟨a1, by rw [a2, wtT_eval (plcT_eval e hlow) hlow hbf h64]⟩
    · obtain ⟨a1, a2⟩ := tap_at t2 hi h y hy
      have e : W.ρ t i 110241 = plc W t i := by unfold plc; rw [h]; rfl
      exact ⟨a1, by rw [a2, wtT_eval (plcT_eval e hlow) hlow hbf h64]⟩
  · have h3 := List.all_eq_true.1 t3 _ h
    obtain ⟨a1, a2⟩ := tap_at h3 hi rfl y hy
    have e : W.ρ t i (bif Nat.blt (W.pc t i) 575 then 105125 else 110241) = plc W t i := by
      unfold plc; by_cases h5 : W.pc t i < 575
      · rw [ite_eq_left h5, show Nat.blt (W.pc t i) 575 = true by rw [blt_dec, decide_eq_true_eq]; exact h5]; rfl
      · rw [ite_eq_right h5, show Nat.blt (W.pc t i) 575 = false by rw [blt_dec, decide_eq_false_iff_not]; exact h5]; rfl
    have ho : o ≤ 8 := by simp only [owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
    exact ⟨a1, by rw [a2, owT_eval (z := .var _) e hlow hbf h64 (by omega)]; congr 1; omega⟩

theorem load_role : ((wtLd ++ owLd.map (·.1)).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 8 w) = true := by decide +kernel
/-- **What the epilogue loads**: weights and origins of the 240 places of its task's block. -/
theorem load_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ wtLd ∨ ∃ c, (W.pc t i, c) ∈ owLd) (hb : W.ρ t i 23468 ≤ 87) :
    ∃ z < 240, (W.pc t i ∈ wtLd → ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 246381312 + 4 * (240 * W.ρ t i 23468 + z))) ∧
      ((∃ c, (W.pc t i, c) ∈ owLd) → ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 155357956 + 12 * (240 * W.ρ t i 23468 + z))) := by
  have T := W.way t
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h64, -⟩ := buf_room W
  have h32 := ln_lt t
  have hln : W.ρ t i 2 = ln t := ln_num hi.le
  have hm : W.pc t i ∈ wtLd ++ owLd.map (·.1) := List.mem_append.2 (hpc.imp id fun ⟨c, h⟩ => List.mem_map.2 ⟨_, h, rfl⟩)
  have h24 : 24 ≤ W.pc t i ∧ 118 ≤ W.pc t i := (by decide : ∀ p ∈ wtLd ++ owLd.map (·.1), 24 ≤ p ∧ 118 ≤ p) _ hm
  have hbf := buf hi.le hp h24.2 Nx.lt
  have hw : W.ρ t i 284 = wp t := (fit hi.le hp h24.1).1.base 284 rfl
  have hw8 : 8 ≤ wp t ∧ wp t < 16 := by
    refine ⟨?_, W.wp_lt t⟩
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 load_role _ hm) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hi hp h24.1] at h2; simpa [ble_dec] using h2
  obtain ⟨t1, t2⟩ := taps_ld
  have hxor : W.pc t i ∈ wtLd → ¬∃ c, (W.pc t i, c) ∈ owLd := fun h ⟨c, h'⟩ => by
    exact (by decide : ∀ p ∈ wtLd, ∀ x ∈ owLd, x.1 ≠ p) _ h _ h' rfl
  by_cases h : W.pc t i ∈ wtLd
  · obtain ⟨c, hc, h96, hz⟩ : ∃ c, (W.pc t i, c) ∈ [(2990, 0), (3338, 32), (3895, 64), (4438, 96)] ∧ c ≤ 96 ∧ ln t + c < 120 := by
      simp only [wtLd, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact ⟨0, by rw [h]; simp, by decide, by omega⟩
      · exact ⟨32, by rw [h]; simp, by decide, by omega⟩
      · exact ⟨64, by rw [h]; simp, by decide, by omega⟩
      · obtain ⟨r, k1, k2, k3⟩ := last_row
        have hb := T.passed1 (i := i) (p := 4438) (q := 4434) (r := r) (u := 4439) hi.le h (by decide) k3 (by decide) k1 k2 (by decide)
        simp only [Term.eval, op_gt, op_mov, op_add, hln] at hb
        refine ⟨96, by rw [h]; simp, by decide, ?_⟩
        by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
    refine ⟨120 * ((wp t - 8) / 4) + ln t + c, by omega, fun _ y hy => ?_, fun h' => (hxor h h').elim⟩
    obtain ⟨a1, a2⟩ := tap_at (List.all_eq_true.1 t1 _ hc) hi rfl y hy
    exact ⟨a1, by rw [a2, wtT_eval (wtRow_eval hw hw8 hln h32 rfl hb h96) (by omega) hbf h64]⟩
  · obtain ⟨c, hc⟩ := hpc.resolve_left h
    have h112 : c ≤ 112 := (by decide : ∀ x ∈ owLd, x.2 ≤ 112) _ hc
    refine ⟨120 * ((wp t - 8) / 4) + (2 * (wp t % 4) + ln t / 16) + c, ?_, fun h' => (h h').elim, fun _ y hy => ?_⟩
    · have : c % 8 = 0 := (by decide : ∀ x ∈ owLd, x.2 % 8 = 0) _ hc
      omega
    obtain ⟨a1, a2⟩ := tap_at (List.all_eq_true.1 t2 _ hc) hi rfl y hy
    have hz : 120 * ((wp t - 8) / 4) + (2 * (wp t % 4) + ln t / 16) + c < 240 := by omega
    exact ⟨a1, by rw [a2, owT_eval (o := 155357956) (owRow_eval hw hw8 hln h32 rfl hb h112) (by omega) hbf h64 (by decide)]⟩

/-- A store of the second products lies behind all this. -/
theorem second_far {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ second) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j o : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (ho : v + j = bufA k + o) : 246465792 ≤ o := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, h64, -⟩ := buf_room W
  have h3 := List.all_eq_true.1 highs_ok _ h
  unfold highOk at h3
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 h3.2 y hy
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h4.2
  split at g2
  swap
  · cases g2
  rename_i tz heq
  obtain ⟨z, z1, z2⟩ := (Option.any_eq_true _ _).1 g2
  rw [ble_dec, decide_eq_true_eq] at z2
  have hv' := rd_ok N.win N.lt32 N.on.2 g1
  rw [hv, ← strip_eval, heq, show (300532992 : Int) = ((300532992 : Nat) : Int) from rfl, disp_eval] at hv'
  simp only [Term.eval, op_add, buf hi.le hp h3.1 N.lt] at hv'
  have := top_ok (W.ρ t i) z1
  have e := Option.some.inj hv'
  generalize tz.eval (W.ρ t i) = q at *
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.load_at
