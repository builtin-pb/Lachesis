import Kernels.MegaMoeEightGpus.EpiK
import Kernels.MegaMoeEightGpus.EpiO2
import Kernels.MegaMoeEightGpus.PoolD
import Kernels.MegaMoeEightGpus.PutA

/-! # Where the first epilogue stores the numbers between the products, and their scales

A task of kind 1 (3) leaves what one of kind 2 (4) reads: so its bytes are named by `rowsA`, `rowsS` of the kind after it. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

/-- Byte `z` of row `y` of tile `b`, of the 64 that rank `r`'s block makes for slice `s` in a task of kind `kd`; -/
def midB (kd b s r y z : Nat) : Nat := (rowsA (kd + 1)).1 + 3072 * (192 * b + y) + (64 * (2 * s + r) + z)
/-- and byte `z` of that row's scale for that slice and rank. -/
def scaB (kd b s r y z : Nat) : Nat := (rowsS (kd + 1)).1 + 4 * ((rowsS (kd + 1)).2.1 * s + 256 * b + scr y) + 2 * r + z
/-- The round of a copy, or of a store of scales: from which of its half's 96 rows on. -/
def firstRow (p : Nat) : Nat := bif Nat.ble p 4055 then 0 else bif Nat.ble p 4601 then 32 else 64

theorem rank_num {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 0 = rk t := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl

/-! ## The terms -/

def halfT : Term := .binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)
def orT : Term := .binary (.or 32) (.binary (.shl 32) (.var 27676) (.lit 1)) rankM
def colT : Term := .binary (.shl 32) orT (.lit 6)
def rowT (c : Nat) : Term := let z := Term.ternary (.madLo 32) tileM (.lit 192) (.binary (.mulLo 32) halfT (.lit 96)); bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)
theorem copy_terms : (rowCp.all fun p => match line p with
  | (none, .cpBulk (.sp .global) (.sp .shared) dst _ (.tile [[c0, c1]]) none none false) => Nat.ble 3489 p && Nat.blt p 5189 && within path1 p && (rd (bankAt p) dst).any (fun t => sameT (strip t) (mapAtT 144802)) && (rd (bankAt p) c0).any (fun t => sameT (strip t) (strip colT)) && (rd (bankAt p) c1).any fun t => sameT (strip t) (strip (rowT (firstRow p)))
  | _ => false) = true := by decide +kernel
/-- A lane's row in the tile, and the word of its scale. -/
def laneT (c : Nat) : Term := let z := Term.binary (.add 32) (.binary (.mulLo 32) halfT (.lit 96)) (.unary .mov (.var 2)); bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)
def wordT (c : Nat) : Term := .binary (.or 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 2)) (.lit 2)) (.binary (.and 32) (laneT c) (.lit 4294967168))) (.binary (.and 32) (.binary (.shr 32 false) (laneT c) (.lit 5)) (.lit 3))
theorem scale_terms : (midL.all fun x => (raw x.2).any (fun t => sameT (strip t) (strip (.binary (.add 32) (.binary (.shl 32) tileM (.lit 8)) (wordT (firstRow x.1)))) && t.avoids (ans x.2 0) (ans x.1 8)) && within path1 x.1) = true := by decide +kernel

/-! ## Their values -/

theorem half_num : ∀ w < 16, 8 ≤ w → AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [w, 4294967288], 2] = (w - 8) / 4 := by decide
theorem halfT_eval {ρ : Valuation} {w : Nat} (h : ρ 284 = w) (hw : 8 ≤ w ∧ w < 16) : halfT.eval ρ = (w - 8) / 4 := by simp only [halfT, Term.eval, h]; exact half_num w hw.2 hw.1
theorem rankM_is {ρ : Valuation} {r : Nat} (h : ρ 0 = r) (hr : r < 2) : rankM.eval ρ = r := by
  simp only [rankM, Term.eval, h]
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl <;> decide
theorem col_num : ∀ s < 24, ∀ r < 2, AluOp.apply (.shl 32) [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [s, 1], r], 6] = 64 * (2 * s + r) := by decide +kernel
theorem colT_eval {ρ : Valuation} {s r : Nat} (hs : ρ 27676 = s) (hr : ρ 0 = r) (h1 : s < 24) (h2 : r < 2) : colT.eval ρ = 64 * (2 * s + r) := by
  simp only [colT, orT, Term.eval, hs, rankM_is hr h2]; exact col_num s h1 r h2
theorem tile_num : ∀ b < 640, AluOp.apply (.sub 32) [b, AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3435973837], 9], 640]] = b := by decide +kernel
theorem tileM_is {ρ : Valuation} {b : Nat} (hb : ρ 27612 = b) (h : b < 640) : tileM.eval ρ = b := by
  simp only [tileM, Term.eval, hb, tile_num b h, op_sel]; split <;> omega
theorem rowT_eval {ρ : Valuation} {b w c : Nat} (hb : ρ 27612 = b) (h : b < 640) (hw : ρ 284 = w) (h1 : 8 ≤ w ∧ w < 16) (hc : c ≤ 64) : (rowT c).eval ρ = 192 * b + (96 * ((w - 8) / 4) + c) := by
  unfold rowT
  cases h0 : Nat.beq c 0 with
  | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, tileM_is hb h, halfT_eval hw h1, op_mul, op_mad]; omega
  | false => simp only [Bool.cond_false, Term.eval, tileM_is hb h, halfT_eval hw h1, op_mul, op_mad, op_add]; omega
theorem word_num : ∀ c ∈ [0, 32, 64], ∀ w < 8, ∀ l < 32, (wordT c).eval (fun v => if v = 284 then 8 + w else l) = scr (96 * (w / 4) + c + l) := by decide +kernel
theorem wordT_eval {ρ : Valuation} {c w l : Nat} (hc : c ∈ [0, 32, 64]) (hw : ρ 284 = w) (h1 : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h2 : l < 32) : (wordT c).eval ρ = scr (96 * ((w - 8) / 4) + c + l) := by
  have h3 := word_num c hc (w - 8) (by omega) l h2
  rw [show 8 + (w - 8) = w by omega] at h3
  rw [← h3]
  simp only [wordT, laneT, halfT]
  cases Nat.beq c 0 <;> simp [Term.eval, hw, hl]

/-! ## The copies -/

theorem place_of (h : Setup k C) {q z : Nat} (sh : Bool) {o : Nat} (ha : Addr k ((midMap k C sh).base + z) q o) (hz : z < 3072 * (bif sh then 17280 else 122880)) : q = k.r ∧ o = (bif sh then At.sharedInner else At.inner) + z := by
  refine ha.same h h.gpu (z := (bif sh then At.sharedInner else At.inner) + z) (by unfold midMap; exact Nat.add_assoc ..) ?_
  cases sh <;> simp only [Bool.cond_true, Bool.cond_false, At.sharedInner, At.inner, At.size] at * <;> omega

/-- **What a copy of the first epilogue writes**: of the 32 rows of its round and half the 64 bytes of its task's slice and its rank. -/
theorem cp_place (TN : ToldAll W) {e : W.E} {i o : Nat} (L : Copies W e k.r o t i) (hw : W.H.Writes e) (hm : W.pc t i ∈ rowCp) :
    ∃ y z, 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) ≤ y ∧ y < 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + 32 ∧ z < 64 ∧ o = midB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) y z := by
  obtain ⟨dw, sw, dst, src, sz, mb, hl, vd, vs, hvd, hvs, h⟩ := L.at_
  have N := W.nx (List.getElem?_eq_getElem L.lt)
  have ok := List.all_eq_true.1 copy_terms _ hm
  rw [hl] at ok
  split at ok
  swap
  · cases ok
  rename_i dst' src' c0 c1 heq
  cases heq
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hpath⟩, a1⟩, a2⟩, a3⟩ := ok
  obtain ⟨td, b1, b2⟩ := (Option.any_eq_true _ _).1 a1
  obtain ⟨t0, b3, b4⟩ := (Option.any_eq_true _ _).1 a2
  obtain ⟨t1, b5, b6⟩ := (Option.any_eq_true _ _).1 a3
  have hin : inUse (W.pc t i) = true := inB_in (inB_iff.2 hm) uses_lists.2.2.2.2.2
  obtain ⟨x, hx, hpx⟩ := List.any_eq_true.1 hin
  obtain ⟨hwp, -, h24⟩ := comes_at L.lt L.past hx (Nat.eq_of_beq_eq_true hpx).symm
  obtain ⟨n, -, -, hkd, hs, hb⟩ := first_task TN L.lt L.past hwp hpath
  have h284 : W.ρ t i 284 = wp t := (fit L.lt.le L.past h24).1.base 284 rfl
  have hr0 := rank_num (W := W) (t := t) L.lt.le
  have hrow : firstRow (W.pc t i) ≤ 64 := by unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide
  obtain ⟨sh, hsh, hks⟩ : ∃ sh : Bool, W.ρ t i 144802 = (bif sh then 4718592 else 2359296) ∧ (rowsA (W.ρ t i 27604 + 1)).1 = (bif sh then At.sharedInner else At.inner) ∧ (sh = true → W.ρ t i 27612 < 11) := by
    rcases base_kind L.lt.le L.past ⟨h1, h2⟩ with ⟨g1, -, -, g2⟩ | ⟨g1, -, -, g2⟩ <;> rcases hkd with g3 | ⟨g3, g4⟩ <;> rw [g3] at g1 ⊢
    · exact absurd g1 (by decide)
    · exact ⟨true, g2, rfl, fun _ => g4⟩
    · exact ⟨false, g2, rfl, fun h => by cases h⟩
    · exact absurd g1 (by decide)
  have e1 := rd_ok N.win N.lt32 N.on.2 b1
  rw [← strip_eval, sameT_eq b2, mapAtT_eval hsh (by cases sh <;> decide), hvd] at e1
  obtain rfl := Option.some.inj e1
  have htm : (env k t).tmap (2 ^ 42 + bif sh then 4718592 else 2359296) = some (midMap k C sh) := by
    cases sh
    · exact W.set.tmap t (List.mem_of_getElem? (i := 4) rfl)
    · exact W.set.tmap t (List.mem_of_getElem? (i := 13) rfl)
  have v0 : (W.st t i).val (env k t) c0 = some (64 * (2 * W.ρ t i 27676 + rk t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 b3, ← strip_eval, sameT_eq b4, strip_eval, colT_eval rfl hr0 hs (rk_lt t)]
  have v1 : (W.st t i).val (env k t) c1 = some (192 * W.ρ t i 27612 + (96 * ((wp t - 8) / 4) + firstRow (W.pc t i))) := by
    rw [rd_ok N.win N.lt32 N.on.2 b5, ← strip_eval, sameT_eq b6, strip_eval, rowT_eval rfl hb h284 hwp hrow]
  rw [ite_eq_right (by decide)] at h
  rcases h with ⟨h, -⟩ | ⟨M, ps, hc, hM, h⟩
  · rw [htm] at h; cases h
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩
  swap
  · exact absurd hw h
  obtain ⟨p, hp, ha⟩ := h.resolve_right (by simp)
  obtain rfl | ⟨h, -⟩ := hM
  swap
  · rw [htm] at h; cases h
  rw [htm, Env.copies_tile] at hc
  simp only [show ¬(Win.sp Space.shared = Win.sp Space.global) by decide, ite_false] at hc
  replace hc := bind_iff.1 hc; obtain ⟨cs, c2, hc⟩ := hc
  replace hc := bind_iff.1 hc; obtain ⟨m', c3, hc⟩ := hc
  cases c3
  replace hc := bind_iff.1 hc; obtain ⟨_, -, hc⟩ := hc
  replace hc := bind_iff.1 hc; obtain ⟨_, -, hc⟩ := hc
  replace hc := bind_iff.1 hc; obtain ⟨ps0, c5, hc⟩ := hc
  cases hc
  simp only [List.mapM_cons, List.mapM_nil, v0, v1, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at c2
  have hrk := rk_lt t
  rw [← c2, toInt_low (by omega), toInt_low (by omega)] at c5
  obtain ⟨⟨g, a⟩, h12, h13⟩ := List.mem_filterMap.1 hp
  obtain ⟨g', rfl, rfl⟩ := Option.map_eq_some_iff.1 h13
  obtain ⟨x0, y0, b0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := tile_two (m := midMap k C sh) (a0 := ⟨3072, 1, 64, 1⟩) (a1 := ⟨bif sh then 17280 else 122880, 3072, 32, 1⟩) c5 rfl rfl rfl _ h12 g' rfl
  have d6 := d6 rfl
  change x0 < 3072 at d1
  change y0 < _ at d2
  change b0 < 1 at d7
  change (y0 : Int) < _ + ((32 : Nat) : Int) at d4
  change (x0 : Int) < _ + ((64 : Nat) : Int) at d6
  change g' = (midMap k C sh).base + (x0 * 1 + y0 * 3072) + b0 at d8
  rw [show g' = (midMap k C sh).base + (x0 + 3072 * y0) by omega] at ha
  obtain ⟨-, ho⟩ := place_of W.set sh ha (by cases sh <;> simp only [Bool.cond_true, Bool.cond_false] at d2 ⊢ <;> omega)
  refine ⟨y0 - 192 * W.ρ t i 27612, x0 - 64 * (2 * W.ρ t i 27676 + rk t), by omega, by omega, by omega, ?_⟩
  rw [ho, midB, hks.1]
  omega
/-! ## The stores of scales -/

theorem or_low {n r : Nat} (hr : r < 2) : 4 * n ||| 2 * r = 4 * n + 2 * r := (Nat.two_pow_add_eq_or_of_lt (i := 2) (b := 2 * r) (by omega) n).symm
theorem adrM_is {ρ : Valuation} {B c Z G s r n : Nat} (hB : ρ 1036 = B) (h64 : B + 3699186432 ≤ 2 ^ 64) (hz : ρ 144800 = Z) (hz' : Z ≤ 1870732032) (hG : ρ 144801 = G) (hG' : G ≤ 983040) (hs : ρ 27676 = s) (hs' : s < 24) (hr : ρ 0 = r) (hr' : r < 2) (hu : ρ (ans c 0) = n) (hn : n < 200000) :
    (adrM c).eval ρ = B + (Z + 4 * (G * s + n) + 2 * r) := by
  have h1 := half_slice s (by omega) r (by omega)
  rw [adrM, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_or, op_cvt, op_shl _ _ _ (show 2 ≤ 64 by decide) (show 2 < 2 ^ 32 by decide), op_shl _ _ _ (show 1 ≤ 64 by decide) (show 1 < 2 ^ 32 by decide), op_mul, hB, hz, hG, hs, hu, rankM_is hr hr', h1]
  have h2 : G * s ≤ 983040 * 23 := Nat.mul_le_mul hG' (by omega)
  have h3 : s % 2 ^ 32 % 2 ^ 64 = s := by omega
  rw [h3]
  generalize G * s = m at *
  have h4 : ((m % 2 ^ 64 + n % 2 ^ 32 % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 = 4 * (m + n) := by omega
  have h5 : r * 2 ^ 1 % 2 ^ 64 = 2 * r := by omega
  rw [h4, h5, or_low hr']
  omega

/-- **What a store of scales writes**: two bytes for the lane's row of the round. -/
theorem sca_place (TN : ToldAll W) {e : W.E} {i j u o : Nat} {a : Access Loc Empty .thread} (L : Lands W e k.r o t i j a) (hx : (W.pc t i, u) ∈ midL) :
    ∃ z < 2, o = scaB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t) z := by
  obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
  have ok := List.all_eq_true.1 scalesM_ok _ hx
  unfold midOk at ok
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1, -⟩, -⟩, a3⟩, a4⟩, a5⟩, a6⟩ := ok
  obtain ⟨a7, a8⟩ := a1 y hy
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 a8
  obtain rfl := sameT_eq b2
  have N := W.nx (List.getElem?_eq_getElem L.lt)
  have hv' := rd_ok N.win N.lt32 N.on.2 b1
  rw [hv] at hv'
  have hs := List.all_eq_true.1 scale_terms _ hx
  simp only [Bool.and_eq_true] at hs
  obtain ⟨hs, hpath⟩ := hs
  obtain ⟨tu, c1, c2⟩ := (Option.any_eq_true _ _).1 hs
  rw [Bool.and_eq_true] at c2
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by omega
  have hwp : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp L.lt L.past (by omega), W.wp_lt t⟩
  obtain ⟨n, -, -, hkd, hsl, hb⟩ := first_task TN L.lt L.past hwp hpath
  have h284 : W.ρ t i 284 = wp t := (fit L.lt.le L.past h24).1.base 284 rfl
  have hr0 := rank_num (W := W) (t := t) L.lt.le
  have hrow : firstRow (W.pc t i) ∈ [0, 32, 64] := by unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide
  have hln := ln_lt t
  have hu := (W.way t).gave_raw (q := u) L.lt.le rfl (by change W.pc t i < len; unfold len; omega) a3 a4 c1 c2.2
  rw [← strip_eval, sameT_eq c2.1, strip_eval] at hu
  simp only [Term.eval, tileM_is rfl hb, wordT_eval hrow h284 hwp (ln_num L.lt.le) hln, op_add, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at hu
  have hy192 : 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t < 192 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow; omega
  have hsc := scr_lt hy192
  generalize 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t = Y at *
  have hbf : W.ρ t i 1036 = C.buffer k.r k.r := buf_at L.lt.le L.past (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  have hbase : W.ρ t i 144800 = (rowsS (W.ρ t i 27604 + 1)).1 ∧ W.ρ t i 144801 = (rowsS (W.ρ t i 27604 + 1)).2.1 ∧ (rowsS (W.ρ t i 27604 + 1)).1 ≤ 1870732032 ∧ (rowsS (W.ρ t i 27604 + 1)).2.1 ≤ 983040 := by
    rcases base_kind L.lt.le L.past ⟨a5, a6⟩ with ⟨g1, g2, g3, -⟩ | ⟨g1, g2, g3, -⟩ <;> rcases hkd with g4 | ⟨g4, -⟩ <;> rw [g4] at g1 ⊢ <;> rw [g2, g3]
    · exact absurd g1 (by decide)
    · decide
    · decide
    · exact absurd g1 (by decide)
  obtain ⟨z1, z2, z3, z4⟩ := hbase
  have hA := adrM_is (c := u) hbf h64 z1 z3 z2 z4 rfl hsl hr0 (rk_lt t) (show W.ρ t i (ans u 0) = 256 * W.ρ t i 27612 + scr Y by change W.ρ t i (ans u 0) = _ at hu; rw [hu]; omega) (by omega)
  rw [Option.some.inj hv', hA] at ha
  have hG : (rowsS (W.ρ t i 27604 + 1)).2.1 * W.ρ t i 27676 ≤ 983040 * 23 := Nat.mul_le_mul z4 (by omega)
  obtain ⟨-, ho⟩ := ha.same W.set W.set.gpu (z := (rowsS (W.ρ t i 27604 + 1)).1 + 4 * ((rowsS (W.ρ t i 27604 + 1)).2.1 * W.ρ t i 27676 + (256 * W.ρ t i 27612 + scr Y)) + 2 * rk t + j') (Nat.add_assoc ..) (by have := rk_lt t; unfold At.size; omega)
  refine ⟨j', by omega, ?_⟩
  rw [ho, scaB]; omega
end Lachesis.MegaMoeEightGpus.Epi
