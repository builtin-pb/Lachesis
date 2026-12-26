import Kernels.MegaMoe.RestC

/-! # What a run that has ended has cleared: the words of the blocks of rows

Block `e + 1` clears those of expert `e`'s blocks of rows, a thread the word of each, at lines 1000 to 1011. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {N : Nat → Nat}

/-- How often a lane of the first part, in a block that clears, has been at line 892, by its line. -/
def r892 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 580, 0), (580, 616, 1), (616, 893, 0), (893, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
theorem tile_tab : tabX 255 (blkWays 1) r892 [(892, 1)] = true ∧ domOk 348 [(349, 1170), (5924, 5929)] = true ∧ domOk 857 [(858, 1013)] = true ∧ domOk 864 [(865, 1013)] = true ∧ flatOn 893 7 = true ∧ flatOn 969 1 = true ∧ flatOn 1000 11 = true := by decide +kernel
/-- How many blocks of rows number `v` takes, as the text reckons it. -/
def blkV (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var v) (.lit 239)) (.lit 2290649225)) (.lit 7)
theorem blkV_eval (ρ : Valuation) (v : Nat) : (blkV v).eval ρ = blk (ρ v) := blk_eval fun _ => ρ v
/-- The block's expert. -/
def cexT : Term := .binary (.add 32) (.unary .mov (.var 3)) (.lit 4294967295)
theorem tile_said : (line 857 = (none, .shfl .idx 649 650 (.reg 648) (.reg 646) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 857) (.reg 648) = some (.ternary .selp (.var 104864) (.lit 0) (.binary (.setp .eq 32 false) cexT (.unary .mov (.var 2)))) ∧ rd (bankAt 857) (.reg 646) = some cexT) ∧
    line 864 = (none, .redux (.add 32) 0 657 (.reg 655) (.reg 656)) ∧ rd (bankAt 864) (.reg 655) = some (.ternary .selp (blkV 104864) (.lit 0) (.binary (.setp .lt 32 false) (.unary .mov (.var 2)) cexT)) := by decide +kernel
theorem tile_brs : (line 892 = (some (675, true), .bra 1012) ∧ look (bankAt 892) 675 = some (.binary (.setp .ge 32 false) (.unary .mov (.var 1)) (blkV 6956))) ∧
    (line 900 = (some (681, true), .bra 969) ∧ look (bankAt 900) 681 = some (.binary (.setp .lt 32 false) (.binary (.add 32) (blkV 6956) (.unary (.not 32) (.unary .mov (.var 1)))) (.lit 384))) ∧
    (line 970 = (some (726, true), .bra 1000) ∧ look (bankAt 970) 726 = some (.binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (blkV 6956) (.unary (.not 32) (.unary .mov (.var 1)))) (.lit 7)) (.lit 1)) (.lit 3)) (.lit 1))) ∧
    (114592, some (Term.unary .mov (.unary .mov (.var 1)))) ∈ edge 900 969 ∧ edge 970 1000 = [(114848, some (.var 114592))] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by rw [edge_eq% 900 969]; decide, edge_eq% 970 1000⟩
/-- The block of rows that a lane clears the words of, below 88. -/
def tileT : Term := .binary (.mulWide 32 false) (.binary (.sub 32) (.binary (.add 32) (.var 114848) (.var 7012)) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 114848) (.var 7012)) (.lit 3123612579)) (.lit 6)) (.lit 88))) (.lit 4)
/-- The address of a block's word in the table that begins at byte `o`, of 4 bytes a word or of 8. -/
def tileA (o : Nat) : Bool → Term
  | false => .disp (.binary (.add 64) (.var 1036) tileT) 64 o
  | true => .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) tileT) tileT) 64 o
/-- The four words of a block of rows: the line, its register, where they begin, and whether they are of 8 bytes. -/
def tileL : List (Nat × Nat × Nat × Bool) := [(1007, 752, 37632, false), (1008, 752, 4231936, false), (1010, 753, 8426240, true), (1011, 752, 16814848, false)]
theorem tile_lines : ∀ x ∈ tileL, line x.1 = (none, .st .weak (.sp .global) (if x.2.2.2 then 8 else 4) (.disp x.2.1 64 x.2.2.1) [.imm 0]) ∧ ((rd (bankAt x.1) (.disp x.2.1 64 x.2.2.1)).any fun t => sameT (strip t) (tileA x.2.2.1 x.2.2.2)) = true ∧ headOf x.1 = 1000 := by decide +kernel

theorem fold_whole (g : Nat → Nat) : (((List.finRange 32).map fun q : Fin 32 => g q.val).foldl (fun a y => AluOp.apply (.add 32) [a, y]) 0) = (∑ q ∈ Finset.range 32, g q) % 2 ^ 32 := by
  have h1 : ((List.finRange 32).map fun q : Fin 32 => g q.val) = (List.range 32).map g := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
  rw [h1]
  have : ∀ n, ((List.range n).map g).foldl (fun a y => AluOp.apply (.add 32) [a, y]) 0 = (∑ q ∈ Finset.range n, g q) % 2 ^ 32 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.foldl_append, ih, Finset.sum_range_succ]; simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, op_add]; omega
  exact this 32
theorem sumTo_sum (N : Nat → Nat) {m : Nat} : ∀ n, (∑ q ∈ Finset.range n, if q < m then blk (nOf N q) else 0) = sumTo N (min n m)
  | 0 => by rw [Nat.zero_min]; rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sumTo_sum N n]
    by_cases h : n < m
    · rw [ite_eq_left h, Nat.min_eq_left h.le, Nat.min_eq_left h, sumTo]
    · rw [ite_eq_right h, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.add_zero]

namespace World
/-- A lane of the first part knows its expert's rows to its end. -/
theorem knows_day (TN : Lanes W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 852 ≤ W.pc t i ∧ W.pc t i < 1170) : W.ρ t i 104864 = nOf N (ln t) := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom tile_tab.2.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 349 ≤ W.pc t i ∧ W.pc t i < 1170 ∨ _; omega) (T.pc_lt hi)
  have h2 : W.pc t j = 348 := h2
  have h4 : W.pc t (j + 1) = 349 := by
    rcases T.goes (i := j) (by omega) with h4 | ⟨h4, -⟩
    · exact absurd h4 (Nat.ne_of_lt (T.pc_lt (by omega)))
    · rw [show (W.st t j).pc = 348 from h2, show Warp.succs 348 (line 348).1 (line 348).2 = [349] by decide +kernel] at h4
      exact List.mem_singleton.1 h4
  rw [held_own W (.head _) h1.le hi.le h3 (by decide), ← held_own W (.head _) (Nat.le_succ j) (show j + 1 ≤ _ by omega) (fun m h5 h6 => h3 m h5 (by omega)) (by decide)]
  exact knows_d TN (by omega) (hp.mono h1) (by rw [h4]; decide)

/-- **What a block that clears is told**: its expert's rows, and the blocks of rows before them. -/
theorem told_tile (TN : Lanes W N) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 865 ≤ W.pc t i ∧ W.pc t i < 1013) (hc : 1 ≤ t.1.val ∧ t.1.val ≤ 16) : W.ρ t i 6956 = N (t.1.val - 1) ∧ W.ρ t i 7012 = sumTo N (t.1.val - 1) := by
  have T := W.way t
  have hN := TN.each (t.1.val - 1) (by omega)
  have cex : ∀ {u : Thread k} {j : Nat}, u.1 = t.1 → j ≤ (W.runs u).length → cexT.eval (W.ρ u j) = t.1.val - 1 := fun {u j} h1 h2 => by
    simp only [cexT, Term.eval, op_mov, op_add, (tid_num h2).2, h1]; omega
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := tile_said
  have wi : ∀ {K}, K < 865 → within [(K + 1, 1013)] (W.pc t i) = true := fun {K} hK => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  have hold : ∀ {K j}, K < 865 → 800 < K → j < i → W.pc t j = K → (∀ m, j < m → m ≤ i → within [(K + 1, 1013)] (W.pc t m) = true) → W.ρ t i (ans K 0) = W.ρ t (j + 1) (ans K 0) := fun {K j} hK hK' h1 h2 h3 =>
    T.hold_ans (K := K) (k := 0) (i := j + 1) (by decide) (by unfold len; omega) h1 hi.le fun q h4 h5 h6 => by
      have := h3 q h4 h5.le
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      have h6 : W.pc t q = K := h6
      omega
  constructor
  · obtain ⟨j, h1, h2, h3⟩ := T.since_dom tile_tab.2.2.1 hi.le (wi (by decide)) (T.pc_lt hi)
    have h2 : W.pc t j = 857 := h2
    have hj : j < (W.runs t).length := by omega
    have hpj := hp.mono h1.le
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hj hpj (hp j h1) ((congrArg line h2).trans a1) (by decide) (by rw [h2]; exact a2) (by rw [h2]; exact a3) (by rw [cex rfl hj.le]; omega)
    rw [cex rfl hj.le] at c3
    rw [show (6956 : Nat) = ans 857 0 from rfl, hold (by decide) (by decide) h1 h2 h3, ans_is W hj (by decide) (by rw [h2]; decide), h2, a1]
    change ((W.st t (j + 1)).regs 649).getD 0 = _
    rw [g5, Option.getD_some, c8]
    simp only [Term.eval, op_sel, op_eq, op_mov, cex c1 c4.le, ln_num c4.le, c3, ite_true]
    rw [ite_eq_right (by decide), knows_day TN c4 c5 (by rw [c7, h2]; decide), c3, nOf, ite_eq_left (by omega)]; omega
  · obtain ⟨j, h1, h2, h3⟩ := T.since_dom tile_tab.2.2.2.1 hi.le (wi (by decide)) (T.pc_lt hi)
    have h2 : W.pc t j = 864 := h2
    have hj : j < (W.runs t).length := by omega
    have hpj := hp.mono h1.le
    obtain ⟨ins, g1, g2⟩ := sum_all hj hpj (hp j h1) ((congrArg line h2).trans a4) (by rw [h2]; exact a5)
    rw [show (7012 : Nat) = ans 864 0 from rfl, hold (by decide) (by decide) h1 h2 h3, ans_is W hj (by decide) (by rw [h2]; decide), h2, a4]
    change ((W.st t (j + 1)).regs 657).getD 0 = _
    have hs := sum_blk TN.small
    have hm := sumTo_mono N (show t.1.val - 1 ≤ 32 by omega)
    rw [g1, Option.getD_some, redux_of (g := fun q => (fun q => if q < t.1.val - 1 then blk (nOf N q) else 0) q.val) fun q => ?_, fold_whole (fun q => if q < t.1.val - 1 then blk (nOf N q) else 0), sumTo_sum N 32, Nat.min_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g3⟩ := g2 q
    have hq := q.isLt
    have hb := blk_low (nOf_le TN.each q.val)
    have hb' := nOf_le TN.each q.val
    rw [g3, c8]
    simp only [Term.eval, op_sel, op_lt, op_mov, cex c1 c4.le, ln_num c4.le, c3, blkV_eval, knows_day TN c4 c5 (by rw [c7, h2]; decide)]
    by_cases h : q.val < t.1.val - 1
    · have h' : q.val % 2 ^ 32 < (t.1.val - 1) % 2 ^ 32 := by omega
      simp only [h, h', ite_true, Nat.one_ne_zero, ite_false]; rw [Nat.mod_eq_of_lt (by omega)]
    · have h' : ¬q.val % 2 ^ 32 < (t.1.val - 1) % 2 ^ 32 := by omega
      simp only [h, h', ite_true, ite_false]; rfl

theorem _root_.Lachesis.MegaMoe.tileT_eval {ρ : Valuation} {q m b : Nat} (h1 : ρ 114848 = q) (h2 : ρ 7012 = m) (h : m + q = b) (hb : b ≤ 87) : tileT.eval ρ = 4 * b := by
  have h3 : (q + m) % 2 ^ 32 = b := by omega
  have hx : b < 2 ^ 32 := by omega
  have e1 := magic (M := 3123612579) (s := 38) (d := 88) (a := b) (by decide) (by decide) (by decide) (by decide) hx
  have e2 : AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3123612579], 6] = 0 := by
    rw [op_hi, op_shr _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show 3123612579 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide))), Nat.div_div_eq_div_mul]
    rw [show 2 ^ 32 * 2 ^ 6 = 2 ^ 38 by decide, e1]; omega
  simp only [tileT, Term.eval, op_add, h1, h2, h3, e2, op_mul, op_wide32]
  rw [Nat.zero_mul, Nat.zero_mod, op_sub _ _ _ (Nat.zero_le _)]; omega
theorem _root_.Lachesis.MegaMoe.tileA_eval {ρ : Valuation} {b x o : Nat} (hb : ρ 1036 = b) (h64 : b + 371311872 ≤ 2 ^ 64) (hx : tileT.eval ρ = 4 * x) (hx' : x ≤ 87) (ho : o ≤ 22246144) (two : Bool) : (tileA o two).eval ρ = b + (o + (if two then 8 else 4) * x) := by
  cases two <;> (simp only [tileA]; rw [disp_eval]; simp only [Term.eval, op_add, hb, hx]) <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- **The words of each of an expert's blocks of rows are cleared.** -/
theorem Ended.clear_tile (E : W.Ended) {e q o : Nat} (he : e < 16) (hq : q < blk (rowsOf C (rows k) e)) {x : Nat × Nat × Nat × Bool} (hx : x ∈ tileL)
    (h1 : x.2.2.1 + (if x.2.2.2 then 8 else 4) * (sumTo (rowsOf C (rows k)) e + q) ≤ o) (h2 : o < x.2.2.1 + (if x.2.2.2 then 8 else 4) * (sumTo (rowsOf C (rows k)) e + q) + (if x.2.2.2 then 8 else 4)) : W.Cleared (MegaMoe.buf o) := by
  have TN : Lanes W _ := told_lanes W
  have hN := TN.each e he
  have hB := sum_blk TN.small
  have hs := sumTo_succ (rowsOf C (rows k)) (e := e) (by omega)
  have hm := sumTo_mono (rowsOf C (rows k)) (show e + 1 ≤ 32 by omega)
  have hbl := blk_low hN
  generalize hn : rowsOf C (rows k) = N at *
  obtain ⟨t, t1, t2, t3⟩ := W.thread (e + 1) (q / 32) (q % 32) (by omega) (by omega) (by omega)
  have ht : t.2.val = q := by unfold wp at t2; unfold ln at t3; omega
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := tile_brs
  have T := W.way t
  have hlen := E.last t
  obtain ⟨i, hi, hpc⟩ := E.visits (t := t) tile_tab.1 rfl (mask_low (by omega)) (ways1 (by omega))
  have told : ∀ {j}, j < (W.runs t).length → 865 ≤ W.pc t j ∧ W.pc t j < 1013 → W.ρ t j 6956 = N e ∧ W.ρ t j 7012 = sumTo N e ∧ W.ρ t j 1 = q := fun {j} hj h => by
    obtain ⟨h3, h4⟩ := told_tile TN hj (E.past t j) h (by omega)
    rw [t1, Nat.add_sub_cancel] at h3 h4
    exact ⟨h3, h4, (tid_num hj.le).1.trans ht⟩
  -- it goes straight to line 1000
  have g1 : W.pc t (i + 1) = 893 := by
    by_contra hne
    refine (took_br hi hpc b1 b2).1 hne ?_
    obtain ⟨k1, -, k3⟩ := told hi (by rw [hpc]; decide)
    simp only [Term.eval, blkV_eval, op_ge, op_mov, k1, k3]
    exact ite_eq_right (by omega)
  obtain ⟨g2, g3⟩ := ahead (t := t) le_rfl tile_tab.2.2.2.2.1 g1 hi fun n hn => by rw [hlen]; unfold len; omega
  have g2' : i + 1 + 7 < (W.runs t).length := by
    rcases Nat.lt_or_eq_of_le g2 with h | h
    · exact h
    · rw [h, hlen] at g3; unfold len at g3; omega
  have g4 : W.pc t (i + 1 + 7 + 1) = 969 := by
    by_contra hne
    have := (took_br g2' g3 b3 b4).2 hne
    obtain ⟨k1, -, k3⟩ := told g2' (by rw [g3]; decide)
    simp only [Term.eval, blkV_eval, op_lt, op_add, op_not, op_mov, k1, k3] at this
    rw [ite_eq_left (by omega)] at this; cases this
  generalize hI : i + 1 + 7 = I at *
  obtain ⟨g5, g6⟩ := ahead (t := t) le_rfl tile_tab.2.2.2.2.2.1 g4 g2' fun n hn => by rw [hlen]; unfold len; omega
  have g5' : I + 1 + 1 < (W.runs t).length := by
    rcases Nat.lt_or_eq_of_le g5 with h | h
    · exact h
    · rw [h, hlen] at g6; unfold len at g6; omega
  have g7 : W.pc t (I + 1 + 1 + 1) = 1000 := by
    by_contra hne
    have := (took_br g5' g6 b5 b6).2 hne
    obtain ⟨k1, -, k3⟩ := told g5' (by rw [g6]; decide)
    simp only [Term.eval, blkV_eval, op_eq, op_and, op_add, op_not, op_mov, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), k1, k3] at this
    rw [show ((blk (N e) + (2 ^ 32 - 1 - q % 2 ^ 32)) % 2 ^ 32 % 2 ^ 32 / 2 ^ 7 + 1) % 2 ^ 32 = 1 by omega] at this
    revert this; decide
  have v1 : W.ρ t (I + 1 + 1 + 1) 114848 = q := by
    have e1 := edge_far W g2' g3 g4 rfl b7 (by decide)
    have e2 := edge_far W g5' g6 g7 b8 (.head _) (by decide)
    obtain ⟨-, e3⟩ := at_head W g5'.le g6 (by decide) (q := 969) (by decide +kernel) (by decide)
    have e3 := e3 114592 (.inl (by decide))
    rw [show I + 1 + 1 - (970 - 969) = I + 1 by omega] at e3
    simp only [Term.eval, op_mov, (tid_num (W := W) (t := t) g2'.le).1, ht] at e1 e2
    rw [e2, e3, e1]
  -- and on to the four stores
  obtain ⟨p, r, o0, two⟩ := x
  have hp : 1000 < p ∧ p ≤ 1011 ∧ o0 ≤ 22246144 ∧ o0 % 8 = 0 ∧ tab dayT p = some 2 := (by decide : ∀ x ∈ tileL, 1000 < x.1 ∧ x.1 ≤ 1011 ∧ x.2.2.1 ≤ 22246144 ∧ x.2.2.1 % 8 = 0 ∧ tab dayT x.1 = some 2) _ hx
  obtain ⟨l1, l2, l3⟩ := tile_lines _ hx
  obtain ⟨g8, g9⟩ := ahead (t := t) (n := p - 1000) le_rfl (flat_le tile_tab.2.2.2.2.2.2 (by omega)) g7 g5' fun n hn => by rw [hlen]; unfold len; omega
  have g9 : W.pc t (I + 1 + 1 + 1 + (p - 1000)) = p := by omega
  have g8' : I + 1 + 1 + 1 + (p - 1000) < (W.runs t).length := by
    rcases Nat.lt_or_eq_of_le g8 with h | h
    · exact h
    · rw [h, hlen] at g9; unfold len at g9; omega
  have v2 : W.ρ t (I + 1 + 1 + 1 + (p - 1000)) 114848 = q := by
    obtain ⟨-, e3⟩ := at_head W g8'.le g9 (by unfold len; omega) l3 hp.1
    rw [e3 114848 (.inl (by decide)), Nat.add_sub_cancel]; exact v1
  have hb87 : sumTo N e + q ≤ 87 := by omega
  refine E.cleared (by omega) g8' g9 hp.2.2.2.2 (by omega) l1 rfl l2 (fun hb => tileA_eval hb (buf_room W).2.1 (tileT_eval v2 (told g8' (by rw [g9]; omega)).2.1 rfl hb87) hb87 hp.2.2.1 two) ?_ ?_ ?_ h1 h2
  · cases two <;> simp
  · cases two <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
  · cases two <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
end World
end Lachesis.MegaMoe
