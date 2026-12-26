import Kernels.MegaMoeEightGpus.PlacesZ

/-! # The clearing of the tiles' words: every tile of an expert's is come to -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-! ## The numbers of a block's expert -/

/-- The expert that a block clears for, by the block's number. -/
def ownT : Term := .binary (.add 32) (.unary .mov (.var 3)) (.lit 4294967295)
def tilesT (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var v) (.lit 191)) (.lit 2863311531)) (.lit 7)
theorem line838a : line 838 = (none, .shfl .idx 630 631 (.reg 628) (.reg 629) (.imm 31) (.imm 4294967295)) := by decide +kernel
theorem line838b : rd (bankAt 838) (.reg 628) = some (.ternary .selp (.var 105632) (.ternary .selp (.var 105376) (.lit 0) (.binary (.setp .eq 32 false) ownT (.unary .mov (.var 2)))) (.binary (.setp .eq 32 false) (.unary .mov (.var 3)) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 33)))) := by decide +kernel
theorem line838c : rd (bankAt 838) (.reg 629) = some (.binary (.and 32) ownT (.lit 31)) := by decide +kernel
theorem line848a : line 848 = (none, .redux (.add 32) 0 641 (.reg 639) (.reg 640)) := by decide +kernel
theorem line848b : rd (bankAt 848) (.reg 639) = some (.binary (.add 32) (.ternary .selp (tilesT 105376) (.lit 0) (.binary (.setp .lt 32 false) (.unary .mov (.var 2)) ownT)) (.ternary .selp (tilesT 105632) (.lit 0) (.binary (.setp .lt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) ownT))) := by decide +kernel
theorem doms838 : domOk 838 [(839, 972)] = true ∧ domOk 848 [(849, 972)] = true := by decide +kernel

theorem tiles_eval {ρ : Valuation} {v n : Nat} (h : ρ v = n) (hn : n ≤ 98304) : (tilesT v).eval ρ = Arith.blk n := by
  simp only [tilesT, Term.eval, h, op_add, op_hi, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]
  exact blk_raw (by omega)
theorem fold_sum : ∀ (l : List Nat) (a : Nat), a < 2 ^ 32 → l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a = (a + l.sum) % 2 ^ 32
  | [], a, h => by simp only [List.foldl_nil, List.sum_nil, Nat.add_zero]; exact (Nat.mod_eq_of_lt h).symm
  | y :: l, a, h => by
    rw [List.foldl_cons, op_add, fold_sum l _ (Nat.mod_lt _ (by decide)), List.sum_cons, Nat.mod_add_mod, Nat.add_assoc]
theorem redux_ins {o : AluOp} {e : Nat} {ins : Offers} {g : Fin 32 → Nat} (h : ∀ q, (ins q).map (·.arg) = some (g q)) : reduxOf o e ins = ((List.finRange 32).map g).foldl (fun a y => o.apply [a, y]) e := by
  unfold reduxOf
  rw [show (fun k => (ins k).map (·.arg)) = some ∘ g from funext h, List.filterMap_eq_map]
/-- The blocks before expert `e`, lane by lane. -/
theorem off_lanes (M : Nat → Nat) {e : Nat} (he : e ≤ 48) : ∑ q : Fin 32, ((if q.val < e then Arith.blk (M q.val) else 0) + if q.val + 32 < e then Arith.blk (M (q.val + 32)) else 0) = Arith.off M e := by
  rw [Fin.sum_univ_eq_sum_range (fun q => (if q < e then Arith.blk (M q) else 0) + if q + 32 < e then Arith.blk (M (q + 32)) else 0) 32, Finset.sum_add_distrib]
  have h1 : ∑ q ∈ Finset.range 32, (if q + 32 < e then Arith.blk (M (q + 32)) else 0) = ∑ q ∈ Finset.range 32, (if 32 + q < e then Arith.blk (M (32 + q)) else 0) := Finset.sum_congr rfl fun q _ => by rw [Nat.add_comm]
  rw [h1, ← Finset.sum_range_add (fun q => if q < e then Arith.blk (M q) else 0) 32 32, ← Finset.sum_filter]
  unfold Arith.off
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega

namespace World
/-- **What a block that clears knows of its expert**: its rows, and the tiles of the experts before. -/
theorem clear_nums (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 849 ≤ W.pc t i ∧ W.pc t i < 972) {e : Nat} (he : e < 48) (hc : t.1.val = e + 1) : W.ρ t i 6804 = Nr e ∧ W.ρ t i 6884 = Arith.off Nr e := by
  have T := W.way t
  have hl : (W.st t i).pc < tlen := by change W.pc t i < 6503; omega
  have cta : ∀ {u : Thread k} {j}, u.1 = t.1 → j ≤ (W.runs u).length → W.ρ u j 3 = e + 1 := fun {u j} h hj => by
    rw [((W.way u).inv hj).2.2 3 (by decide)]; change ((env k u).start.regs _).getD 0 = _; rw [W.set.initial u]; show u.1.val = _; rw [h]; exact hc
  have hm1 : ∀ {u : Thread k} {j}, u.1 = t.1 → j ≤ (W.runs u).length → ownT.eval (W.ρ u j) = e := fun h hj => by
    simp only [ownT, Term.eval, op_add, op_mov, cta h hj]; omega
  constructor
  · obtain ⟨m, hm, hpm, hs⟩ := T.since_dom doms838.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 839 ≤ W.pc t i ∧ _; exact ⟨by omega, h.2⟩) hl
    have hpm : W.pc t m = 838 := hpm
    have hml : m < (W.runs t).length := by omega
    rw [show (6804 : Nat) = ans 838 0 from rfl, T.hold_ans (K := 838) (k := 0) (i := m + 1) (by decide) (by decide) hm hi.le fun q h3 h4 h5 => by
      have := hs q (by omega) h4.le; rw [h5] at this; exact absurd this (by decide)]
    have hpp := hp.mono hm.le
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hml hpp (hp m hm) (by rw [hpm]; exact line838a) (by decide) (by rw [hpm]; exact line838b) (by rw [hpm]; exact line838c)
      (by simp only [Term.eval, op_and]; exact lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_succ_of_le Nat.and_le_right))
    simp only [Term.eval, hm1 rfl hml.le, op_and, and31] at c3
    have hu : W.pc u i' = 838 := c7.trans hpm
    have hn := knows_low S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
    have hn' := knows_high S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
    have hln : W.ρ u i' 2 = ln u := ln_num c4.le
    have h32 := ln_lt u
    have g7 := T.gave (i := m) hml (k := 0) (r := 630) (by rw [show (W.st t m).pc = 838 from hpm, line838a]; rfl) (by decide)
    rw [show (W.st t m).pc = 838 from hpm, g5, Option.getD_some, c8] at g7
    rw [g7]
    simp only [Term.eval, hn, hn', hln, op_sel, op_mov, op_add, hm1 c1 c4.le, cta c1 c4.le, op_eq]
    have key := pick_of (f := fun e => if e < 48 then Nr e else 0) (l := ln u) (e := e) (a := Nr (ln u)) (b := upper k C (ln u)) (x := if (e + 1) % 2 ^ 32 = (ln u + 33) % 2 ^ 32 % 2 ^ 32 then 1 else 0) (y := if e % 2 ^ 32 = ln u % 2 ^ 32 then 1 else 0)
      he c3 (by simp only [ite_eq_left (show ln u < 48 by omega)]) (by simp only [upper]; split <;> split <;> first | rfl | omega) (by split <;> simp <;> omega) (by split <;> simp <;> omega)
    rw [key]; simp only [he, ite_true]
    exact Nat.mod_eq_of_lt (by have := W.rows_le he; omega)
  · obtain ⟨m, hm, hpm, hs⟩ := T.since_dom doms838.2 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
    have hpm : W.pc t m = 848 := hpm
    have hml : m < (W.runs t).length := by omega
    rw [show (6884 : Nat) = ans 848 0 from rfl, T.hold_ans (K := 848) (k := 0) (i := m + 1) (by decide) (by decide) hm hi.le fun q h3 h4 h5 => by
      have := hs q (by omega) h4.le; rw [h5] at this; exact absurd this (by decide)]
    have hpp := hp.mono hm.le
    obtain ⟨ins, g5, g6⟩ := sum_all hml hpp (hp m hm) (by rw [hpm]; exact line848a) (by rw [hpm]; exact line848b)
    have g7 := T.gave (i := m) hml (k := 0) (r := 641) (by rw [show (W.st t m).pc = 848 from hpm, line848a]; rfl) (by decide)
    rw [show (W.st t m).pc = 848 from hpm, g5, Option.getD_some] at g7
    rw [g7, redux_ins (g := fun q : Fin 32 => ((if q.val < e then Arith.blk (Nr q.val) else 0) + if q.val + 32 < e then Arith.blk (Nr (q.val + 32)) else 0) % 2 ^ 32) fun q => ?_, fold_sum _ _ (by decide), Nat.zero_add]
    · have h1 : ((List.finRange 32).map fun q : Fin 32 => ((if q.val < e then Arith.blk (Nr q.val) else 0) + if q.val + 32 < e then Arith.blk (Nr (q.val + 32)) else 0) % 2 ^ 32).sum = Arith.off Nr e := by
        rw [← off_lanes Nr he.le, ← List.ofFn_eq_map, List.sum_ofFn]
        refine Finset.sum_congr rfl fun q _ => Nat.mod_eq_of_lt ?_
        have b1 : ∀ e' < 48, Arith.blk (Nr e') ≤ 513 := fun e' h => by have := W.rows_le h; unfold Arith.blk; omega
        have := q.isLt
        have b2 : (if q.val < e then Arith.blk (Nr q.val) else 0) ≤ 513 := by split; exacts [b1 _ (by omega), Nat.zero_le _]
        have b3 : (if q.val + 32 < e then Arith.blk (Nr (q.val + 32)) else 0) ≤ 513 := by split; exacts [b1 _ (by omega), Nat.zero_le _]
        omega
      rw [h1]; exact Nat.mod_eq_of_lt (by have := W.off_low he.le; omega)
    · obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g8⟩ := g6 q
      have hu : W.pc u i' = 848 := c7.trans hpm
      have hn := knows_low S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
      have hn' := knows_high S c4 c5 (by rw [hu]; decide) (by rw [hu]; decide)
      have hln : W.ρ u i' 2 = ln u := ln_num c4.le
      have h32 := ln_lt u
      rw [g8, c8]
      simp only [Term.eval, tiles_eval hn (W.rows_le (by omega)), tiles_eval hn' (W.upper_le _), hln, hm1 c1 c4.le, op_lt, op_mov, op_add, op_sel, ← c3]
      congr 1
      rw [Nat.mod_mod]
      congr 1
      have l1 : ((if ln u % 2 ^ 32 < e % 2 ^ 32 then 1 else 0) = 0) = ¬(ln u < e) := by split <;> simp <;> omega
      have l2 : ((if (ln u + 32) % 2 ^ 32 % 2 ^ 32 < e % 2 ^ 32 then 1 else 0) = 0) = ¬(ln u + 32 < e) := by split <;> simp <;> omega
      simp only [l1, l2]
      congr 1
      · by_cases h : ln u < e <;> simp [h]
      · by_cases h : ln u + 32 < e
        · simp only [h, not_true, ite_false, ite_true, upper]; rw [ite_eq_left (by omega)]
        · simp [h]
end World
end Lachesis.MegaMoeEightGpus
