import Kernels.MegaMoeEightGpus.PoolP
import Kernels.MegaMoeEightGpus.SlotR
import Kernels.MegaMoeEightGpus.Places2

/-! # Where a turn's stores go -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The place's row in its tile. -/
def rowRemT : Term := .binary (.sub 32) placeT (.binary (.mulLo 32) (.binary (.mulHi 32 false) placeT (.lit 22369622)) (.lit 192))
/-- The place's tile, from line 649 on. -/
def tileNo : Term := .binary (.sub 16) (.unary (.cvt 16 32 false) (.binary (.mulHi 32 false) placeT (.lit 22369622))) (.binary (.mulLo 16) (.binary (.shr 16 false) (.binary (.mulHi 16 false) (.unary (.cvt 16 32 false) (.binary (.mulHi 32 false) placeT (.lit 22369622))) (.lit 3277)) (.lit 5)) (.lit 640))
/-- The bits of the row's word; and the word in a column. -/
def rowBitsT : Term := .binary (.or 32) (.binary (.and 32) (.binary (.shl 32) rowRemT (.lit 2)) (.lit 124)) (.binary (.and 32) rowRemT (.lit 128))
def colWordT : Term := .binary (.or 32) (.binary (.or 32) (.var 5660) (.binary (.and 32) (.binary (.shr 32 false) rowRemT (.lit 5)) (.lit 3))) (.binary (.mulWide 16 false) (.var 5292) (.lit 256))
theorem raw649' : raw 649 = some tileNo := by decide +kernel
theorem raw695' : raw 695 = some rowBitsT := by decide +kernel
theorem raw699' : raw 699 = some colWordT := by decide +kernel
theorem col_doms : headOf 699 ≤ 695 ∧ domOk 699 [(700, 722)] = true ∧ domOk 649 [(650, 722)] = true := by decide +kernel
/-- The words that the turn stores: where. -/
def lanesT : Term := .binary (.mulLo 32) (.unary .mov (.var 2)) (.lit 983040)
def putAtT (x : Term) (o : Int) : Term := .disp (.binary (.add 64) (.unary .mov (.var 1036)) x) 64 o
def spotT : Term := .binary (.sub 32) placeT (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) placeT (.lit 559241)) (.lit 4)) (.lit 122880))
def wideN (x : Term) (n : Nat) : Term := .binary (.mulWide 32 false) x (.lit n)
/-- The stores' lines, each with its address. -/
def putsT : List (Nat × Term) := [(709, putAtT (wideN (.binary (.add 32) (.var 5692) lanesT) 4) 1272552192), (721, putAtT (wideN (.binary (.add 32) (.binary (.add 32) lanesT (.var 5692)) (.lit 31457280)) 4) 1272552192),
  (743, putAtT (wideN spotT 4) 1492753152), (746, putAtT (wideN placeT 12) 155357952), (747, putAtT (wideN placeT 12) 155357956), (748, putAtT (wideN placeT 12) 155357960)]
theorem puts_lines : (putsT.all fun x => match line x.1 with | (none, .st .weak (.sp .global) w a [_]) => Nat.beq w 4 && (rd (bankAt x.1) a).any (fun t => sameT t x.2) | _ => false) = true ∧ putsT.map (·.1) = pullSt := by decide +kernel
theorem gate711 : line 711 = (some (552, true), .bra 722) ∧ look (bankAt 711) 552 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) (.lit 55)) ∧ headOf 721 ≤ 711 := by decide +kernel

/-! ## In numbers -/
theorem row_scr : ∀ r < 192, AluOp.apply (.or 32) [AluOp.apply (.or 32) [AluOp.apply (.and 32) [AluOp.apply (.shl 32) [r, 2], 124], AluOp.apply (.and 32) [r, 128]], AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [r, 5], 3]] = scr r := by decide +kernel
theorem tile_256 : ∀ q < 559, AluOp.apply (.mulWide 16 false) [q, 256] = q * 256 := by decide +kernel
theorem tile_no : ∀ q < 559, AluOp.apply (.sub 16) [AluOp.apply (.cvt 16 32 false) [q], AluOp.apply (.mulLo 16) [AluOp.apply (.shr 16 false) [AluOp.apply (.mulHi 16 false) [AluOp.apply (.cvt 16 32 false) [q], 3277], 5], 640]] = q := by decide +kernel
theorem tile_hi {p : Nat} (h : p < 107328) : p % 2 ^ 32 * (22369622 % 2 ^ 32) / 2 ^ 32 = p / 192 := by
  have h1 := (Arith.ring_values (show p < 122880 by omega)).2.1
  rw [Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 22369622 < 2 ^ 32 by decide)]
  exact h1
theorem spot_hi {p : Nat} (h : p < 107328) : p % 2 ^ 32 * (559241 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 4 = 0 := by
  rw [Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 559241 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (show p * 559241 / 2 ^ 32 < 2 ^ 32 by omega)]
  exact (Arith.ring_values (show p < 122880 by omega)).2.2.2
theorem tileNo_eval {ρ : Valuation} {p : Nat} (hp : placeT.eval ρ = p) (h : p < 107328) : tileNo.eval ρ = p / 192 := by
  have h1 : AluOp.apply (.mulHi 32 false) [p, 22369622] = p / 192 := by rw [op_hi]; exact tile_hi h
  simp only [tileNo, Term.eval, hp]
  rw [h1]
  exact tile_no _ (by omega)
theorem rowRemT_eval {ρ : Valuation} {p : Nat} (hp : placeT.eval ρ = p) (h : p < 107328) : rowRemT.eval ρ = p % 192 := by
  have h1 : AluOp.apply (.mulHi 32 false) [p, 22369622] = p / 192 := by rw [op_hi]; exact tile_hi h
  simp only [rowRemT, Term.eval, hp]
  rw [h1, op_mul, op_sub _ _ _ (by omega)]
  omega
theorem spotT_eval {ρ : Valuation} {p : Nat} (hp : placeT.eval ρ = p) (h : p < 107328) : spotT.eval ρ = p := by
  simp only [spotT, Term.eval, hp]
  rw [op_hi, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide), spot_hi h, op_mul, op_sub _ _ _ (by omega)]
  omega
theorem col_num {t s : Nat} (h : s < 256) (ht : t < 559) : (s ||| t * 256) % 2 ^ 32 = 256 * t + s := by
  rw [show s ||| t * 256 = 2 ^ 8 * t + s by rw [Nat.or_comm, Nat.mul_comm t 256]; exact (Nat.two_pow_add_eq_or_of_lt (i := 8) h t).symm]
  omega
theorem colWordT_eval {ρ : Valuation} {p : Nat} (hp : placeT.eval ρ = p) (h : p < 107328) (h1 : ρ 5292 = p / 192) (h2 : ρ 5660 = rowBitsT.eval ρ) : colWordT.eval ρ = 256 * (p / 192) + scr (p % 192) := by
  have hs := scr_lt (show p % 192 < 192 from Nat.mod_lt _ (by decide))
  simp only [colWordT, rowBitsT, Term.eval, h1, h2, rowRemT_eval hp h]
  rw [row_scr _ (Nat.mod_lt _ (by decide)), tile_256 _ (by omega), op_or]
  exact col_num hs (by omega)
theorem putAtT_eval {ρ : Valuation} {x : Term} {b n o : Nat} (hb : ρ 1036 = b) (hx : x.eval ρ = n) (hn : n < 2 ^ 35) (h : b + n + o < 2 ^ 64) : (putAtT x (o : Int)).eval ρ = b + (n + o) := by
  rw [putAtT, disp_eval]
  simp only [Term.eval, hb, hx, op_mov, op_add]
  omega
theorem wideN_eval {ρ : Valuation} {x : Term} {n m : Nat} (hx : x.eval ρ = n) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) : (wideN x m).eval ρ = n * m := by
  simp only [wideN, Term.eval, hx, op_wide32, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

namespace World
/-- A place's tile and the word in a column that a scale of its row goes to, in the lines that store the scales. -/
theorem col_at (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 700 ≤ W.pc t i ∧ W.pc t i < 722) : W.ρ t i 5692 = 256 * (W.place t i / 192) + scr (W.place t i % 192) := by
  have T := W.way t
  obtain ⟨r4, d1, d2⟩ := col_doms
  have wi : ∀ {a b q : Nat}, within [(a, b)] q = true ↔ a ≤ q ∧ q < b := fun {a b q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  -- line 699, in the turn
  obtain ⟨m, hm, hpm, hs⟩ := T.since_dom d1 hi.le (wi.2 h) (by change W.pc t i < tlen; unfold tlen; omega)
  have hpm : W.pc t m = 699 := hpm
  have hs : ∀ q, m < q → q ≤ i → 700 ≤ W.pc t q ∧ W.pc t q < 722 := fun q h1 h2 => wi.1 (hs q h1 h2)
  have hml : m < (W.runs t).length := by omega
  have hpl : W.place t m = W.place t i := place_same S hml hi (hp.mono hm.le) hp (by unfold Turning; omega) (by unfold Turning; omega) ⟨rfl, rfl⟩
    (cnt_same hm.le fun q h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [show (W.st t m).pc = 699 from hpm]; decide
      · have := hs q h1 h2.le; change W.pc t q ≠ 777; omega).symm
  have hlt := place_lt S hml (hp.mono hm.le) (by unfold Turning; omega)
  -- line 649, in the turn
  obtain ⟨m', hm', hpm', hs'⟩ := T.since_dom d2 hml.le (wi.2 (by change 650 ≤ W.pc t m ∧ W.pc t m < 722; omega)) (by change W.pc t m < tlen; unfold tlen; omega)
  have hpm' : W.pc t m' = 649 := hpm'
  have hs' : ∀ q, m' < q → q ≤ m → 650 ≤ W.pc t q ∧ W.pc t q < 722 := fun q h1 h2 => wi.1 (hs' q h1 h2)
  have hml' : m' < (W.runs t).length := by omega
  have hpl' : W.place t m' = W.place t m := place_same S hml' hml (hp.mono (by omega)) (hp.mono hm.le) (by unfold Turning; omega) (by unfold Turning; omega) ⟨rfl, rfl⟩
    (cnt_same hm'.le fun q h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [show (W.st t m').pc = 649 from hpm']; decide
      · have := hs' q h1 h2.le; change W.pc t q ≠ 777; omega).symm
  have gv : ∀ {q j : Nat} {tm : Term}, j < (W.runs t).length → W.pc t j = q → q < tlen → raw q = some tm → ((Instr.dsts (line q).2)[0]?).isSome → W.ρ t (j + 1) (ans q 0) = tm.eval (W.ρ t j) := fun {q j tm} h1 h2 h3 h4 h5 => by
    subst h2
    have h6 := raw_ok (T.nx h1) h4
    obtain ⟨r, h7⟩ := Option.isSome_iff_exists.1 h5
    have h8 := T.gave h1 (k := 0) h7 (by decide)
    rw [show (Instr.dsts (line (W.st t j).pc).2)[0]? = some r from h7, Option.bind_some, ← h8] at h6
    exact h6
  have e1 : W.ρ t m 5292 = W.place t i / 192 := by
    rw [show W.ρ t m 5292 = W.ρ t (m' + 1) 5292 from T.hold_ans (K := 649) (k := 0) (by decide) (by decide) hm' hml.le fun q h1 h2 h3 => by
      have h3 : W.pc t q = 649 := h3; have := hs' q (by omega) h2.le; omega]
    rw [show W.ρ t (m' + 1) 5292 = _ from gv (q := 649) hml' hpm' (by decide) raw649' (by decide), tileNo_eval (p := W.place t i) (by rw [← hpl, ← hpl']; rfl) (by omega)]
  have e2 := T.gave_raw (i := m) (q := 695) hml.le hpm (by decide) r4 (by decide) raw695' (by decide)
  have e3 : placeT.eval (W.ρ t m) = W.place t i := hpl
  rw [show W.ρ t i 5692 = W.ρ t (m + 1) 5692 from T.hold_ans (K := 699) (k := 0) (by decide) (by decide) hm hi.le fun q h1 h2 h3 => by
      have h3 : W.pc t q = 699 := h3; have := hs q (by omega) h2.le; omega,
    show W.ρ t (m + 1) 5692 = _ from gv (q := 699) hml hpm (by decide) raw699' (by decide)]
  rw [hpl] at hlt
  exact colWordT_eval e3 hlt e1 e2
/-- **Where a turn's stores go.** -/
theorem put_adr (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ pullSt) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) :
    (∃ x, line (W.pc t i) = (none, .st .weak (.sp .global) 4 y.1 [x])) ∧ y.2 = 4 ∧ Lane (W.pc t i) (ln t) ∧ (W.st t i).val (env k t) y.1 = some (C.buffer k.r k.r + putAt (W.pc t i) (ln t) (W.place t i)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hln := ln_num (W := W) (t := t) hi.le
  have hl32 : ln t < 32 := Nat.mod_lt _ (by decide)
  have hb : W.ρ t i 1036 = C.buffer k.r k.r := buf_at hi.le hp (by revert h; generalize W.pc t i = p; revert p; decide) (by revert h; generalize W.pc t i = p; revert p; decide)
  have h64 : C.buffer k.r k.r + 3699186432 ≤ 2 ^ 64 := (buf_room W W.set.gpu).2.1
  have hT : Turning (W.pc t i) := by unfold Turning; revert h; generalize W.pc t i = p; revert p; decide
  have hlt := place_lt S hi hp hT
  have hpl : placeT.eval (W.ρ t i) = W.place t i := rfl
  obtain ⟨g1, g2⟩ := puts_lines
  rw [← g2] at h
  obtain ⟨⟨p, tm⟩, h1, h2⟩ := List.mem_map.1 h
  have h2 : p = W.pc t i := h2
  subst h2
  have g3 := List.all_eq_true.1 g1 _ h1
  simp only at g3
  split at g3
  swap
  · cases g3
  rename_i w a x hln'
  rw [Bool.and_eq_true, Nat.beq_eq] at g3
  obtain ⟨rfl, g3⟩ := g3
  obtain ⟨tm', g4, g5⟩ := (Option.any_eq_true _ _).1 g3
  obtain rfl := sameT_eq g5
  have hya : y = (a, 4 * 1) := by rw [hln'] at hy; exact List.mem_singleton.1 hy
  subst hya
  have hv := rd_ok N.win N.lt32 N.on.2 g4
  refine ⟨⟨x, hln'⟩, rfl, ?_⟩
  have lanes_ : lanesT.eval (W.ρ t i) = 983040 * ln t := by simp only [lanesT, Term.eval, hln, op_mov, op_mul]; omega
  have hsc := scr_lt (show W.place t i % 192 < 192 from Nat.mod_lt _ (by decide))
  rw [show (W.st t i).val (env k t) (a, 4 * 1).1 = _ from hv]
  simp only [putsT, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
  rcases h1 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ <;> rw [hpc]
  · have hc := col_at S hi hp (by omega)
    refine ⟨⟨hl32, by omega⟩, congrArg some ?_⟩
    rw [show (1272552192 : Int) = ((1272552192 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval (n := 983040 * ln t + W.ρ t i 5692) (by simp only [Term.eval, lanes_, op_add]; omega) (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
  · have hc := col_at S hi hp (by omega)
    obtain ⟨b1, b2, b3⟩ := gate711
    have hg := (W.way t).passed1 (i := i) (p := 721) (q := 711) (r := 552) (u := 722) hi.le hpc (by decide) b3 (by decide) b1 b2 (by decide)
    simp only [Term.eval, op_gt, op_add, op_mov, hln] at hg
    have h24 : ln t < 24 := by by_contra h3; rw [ite_eq_left (by omega)] at hg; cases hg
    refine ⟨⟨hl32, fun _ => h24⟩, congrArg some ?_⟩
    rw [show (1272552192 : Int) = ((1272552192 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval (n := 983040 * ln t + W.ρ t i 5692 + 31457280) (by simp only [Term.eval, lanes_, op_add]; omega) (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
  · refine ⟨⟨hl32, by omega⟩, congrArg some ?_⟩
    rw [show (1492753152 : Int) = ((1492753152 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval (spotT_eval hpl hlt) (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
  · refine ⟨⟨hl32, by omega⟩, congrArg some ?_⟩
    rw [show (155357952 : Int) = ((155357952 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval hpl (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
  · refine ⟨⟨hl32, by omega⟩, congrArg some ?_⟩
    rw [show (155357956 : Int) = ((155357956 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval hpl (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
  · refine ⟨⟨hl32, by omega⟩, congrArg some ?_⟩
    rw [show (155357960 : Int) = ((155357960 : Nat) : Int) from rfl, putAtT_eval hb (wideN_eval hpl (by omega) (by decide)) (by omega) (by omega)]
    simp only [putAt]; omega
/-- What such a store records. -/
theorem turn_rec (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ pullSt) : ∃ x : Nat, (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (putAt (W.pc t i) (ln t) (W.place t i)) 4, .write .weak x⟩]], []⟩ ∧
    ∃ a s y, line (W.pc t i) = (none, .st .weak (.sp .global) 4 a [s]) ∧ (W.st t i).val (env k t) s = some y ∧ x = y % 2 ^ (8 * 4) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hT : Turning (W.pc t i) := by unfold Turning; revert h; generalize W.pc t i = p; revert p; decide
  have hlt := place_lt S hi hp hT
  obtain ⟨y, hy⟩ : ∃ y, y ∈ gtaps (line (W.pc t i)).2 := by
    have := List.all_eq_true.1 (by decide +kernel : (pullSt.all fun p => !(gtaps (line p).2).isEmpty) = true) _ h
    cases h1 : gtaps (line (W.pc t i)).2 with
    | nil => rw [h1] at this; cases this
    | cons a l => exact ⟨a, .head _⟩
  obtain ⟨⟨x, hln⟩, -, ⟨h1, h2⟩, ha⟩ := put_adr S hi hp h hy
  obtain ⟨y', -, hy'⟩ := N.reads hln x (by simp [Guard.srcs, Instr.srcs])
  have hsc := scr_lt (show W.place t i % 192 < 192 from Nat.mod_lt _ (by decide))
  have hroom : putAt (W.pc t i) (ln t) (W.place t i) + 4 ≤ At.size ∧ putAt (W.pc t i) (ln t) (W.place t i) % 4 = 0 := by
    have hs : At.size = 3699186432 := rfl
    rw [hs]
    simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;> simp only [putAt] <;> constructor <;> omega
  exact ⟨_, hr.trans (congrArg some (N.rec_st1 hln ha (W.set.bytes_buf t W.set.gpu hroom.1 (by decide) (by decide) hroom.2) hy')), _, _, _, hln, hy', rfl⟩
/-- **What a turn stores is there** once its line is done. -/
theorem put_there (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) (h : W.pc t i ∈ pullSt) : ∃ w, W.Put w t i := by
  obtain ⟨x, hr, -⟩ := turn_rec S hi hp h
  obtain ⟨w, hw⟩ := there hi hd (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hr))
  exact ⟨w, .inr ⟨h, x, hw, hr⟩⟩
end World
end Lachesis.MegaMoeEightGpus
