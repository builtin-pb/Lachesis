import Kernels.MegaMoeEightGpus.RowT

/-! # The row that a lane pulls is one of the table's

Continues `RowT`: the lanes' ballot, least and number at 600 to 610 give a rank and a place (`World.rank_in`, `World.row_least`), and what the poll at 623 reads there is a row's word (`World.near`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## What a warp makes of its lanes' numbers -/

theorem redux_zero {ins : Offers} (h : ∀ q, (ins q).map (·.arg) = some 0) : reduxOf (.add 32) 0 ins = 0 := by
  unfold reduxOf
  rw [show (fun k => (ins k).map (·.arg)) = fun _ => some 0 from funext h]
  decide
theorem fold_min : ∀ (l : List Nat) (e : Nat), l.foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) e ≤ e ∧ ∀ x ∈ l, l.foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) e ≤ x
  | [], e => ⟨le_rfl, fun x h => by cases h⟩
  | y :: l, e => by
    obtain ⟨h1, h2⟩ := fold_min l (AluOp.apply (.min 32 false) [e, y])
    have h3 : AluOp.apply (.min 32 false) [e, y] ≤ e ∧ AluOp.apply (.min 32 false) [e, y] ≤ y := by
      rw [op_min]; exact ⟨(Nat.min_le_left ..).trans (Nat.mod_le ..), (Nat.min_le_right ..).trans (Nat.mod_le ..)⟩
    refine ⟨h1.trans h3.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans h3.2
    · exact h2 x hx
theorem redux_least {ins : Offers} {e x : Nat} {q : Fin 32} (h : (ins q).map (·.arg) = some x) : reduxOf (.min 32 false) e ins ≤ x :=
  (fold_min _ e).2 x (List.mem_filterMap.2 ⟨q, List.mem_finRange q, h⟩)
/-- The ballot of a warp in which no lane above 7 votes yes, as a sum over the ranks. -/
theorem ballot_low {ins : Offers} (h : ∀ q : Fin 32, 8 ≤ q.val → (ins q).any (·.arg != 0) = false) : ∃ v : Fin 8 → Bool, voteOf .ballot ins = ∑ q, if v q then 2 ^ q.val else 0 := by
  refine ⟨fun q => (ins ⟨q.val, by omega⟩).any (·.arg != 0), ?_⟩
  rw [← Arith.ballot_eight]
  unfold voteOf
  simp only
  congr 1
  refine List.filter_congr fun q _ => ?_
  split
  · rfl
  · exact h q (by omega)

/-! ## The lines 600 to 616 -/

theorem line600 : line 600 = (none, .redux (.add 32) 0 449 (.reg 447) (.reg 448)) ∧ rd (bankAt 600) (.reg 447) = some (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 107169) (.lit 0))) := by decide +kernel
theorem line601 : line 601 = (none, .redux (.min 32 false) 4294967295 450 (.reg 445) (.reg 448)) ∧ rd (bankAt 601) (.reg 445) = some (.ternary .selp (.lit 4294967295) (.var 107169) (.binary (.setp .eq 32 false) (.var 107169) (.lit 0))) := by decide +kernel
theorem line604 : line 604 = (some (452, true), .bra 6487) ∧ look (bankAt 604) 452 = some (.binary (.setp .ge 32 false) (.var 107170) (.binary (.mulLo 32) (.var 4908) (.var 4900))) := by decide +kernel
theorem line606 : line 606 = (none, .alu (.div 32 false) 454 [.reg 443, .reg 449]) ∧ rd (bankAt 606) (.reg 443) = some (.var 107170) ∧ rd (bankAt 606) (.reg 449) = some (.var 4900) := by decide +kernel
theorem line610 : line 610 = (none, .vote .ballot 458 (.reg 453) false (.reg 457)) ∧ rd (bankAt 610) (.reg 453) = some (.binary (.setp .ne 32 false) (.var 107169) (.lit 0)) := by decide +kernel
theorem line614 : line 614 = (none, .alu .fns 462 [.reg 458, .imm 0, .reg 461]) ∧ rd (bankAt 614) (.reg 458) = some (.var 4980) ∧ rd (bankAt 614) (.reg 461) = some (.binary (.add 32) (.binary (.sub 32) (.var 107170) (.binary (.mulLo 32) (.var 4948) (.var 4900))) (.lit 1)) := by decide +kernel
theorem shared_past : sharedVar 107168 = true := by decide +kernel
theorem quot_num {x f l : Nat} (h : ¬(l * f) % 2 ^ 32 % 2 ^ 32 ≤ x % 2 ^ 32) : f % 2 ^ 32 ≠ 0 ∧ x % 2 ^ 32 / (f % 2 ^ 32) < l := by
  have h0 : f % 2 ^ 32 ≠ 0 := fun h0 => h (by
    have : (l * f) % 2 ^ 32 = 0 := by rw [Nat.mul_mod, h0]; simp
    rw [this]; exact Nat.zero_le _)
  refine ⟨h0, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)).2 ?_⟩
  have h1 : (l * f) % 2 ^ 32 ≤ l * (f % 2 ^ 32) := by
    rw [Nat.mul_mod, Nat.mod_mul_mod]
    exact (Nat.mod_le _ _)
  rw [Nat.mod_mod] at h
  omega
theorem div_gives {x y n : Nat} (h : AluOp.gives (.div 32 false) [x, y] n = true) (hy : y % 2 ^ 32 ≠ 0) : n = x % 2 ^ 32 / (y % 2 ^ 32) := by
  have e1 : AluOp.gives (.div 32 false) [x, y] n = (match (if y % 2 ^ 32 = 0 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == x % 2 ^ 32 / (y % 2 ^ 32)) := rfl
  rw [e1, ite_eq_right hy] at h
  exact beq_iff_eq.1 h
theorem fns_gives {x c n : Nat} (h : AluOp.gives .fns [x, 0, c] n = true) (hc : c % 2 ^ 32 ≠ 2 ^ 31) : n = AluOp.apply .fns [x, 0, c] := by
  have e1 : AluOp.gives .fns [x, 0, c] n = (match (if 32 ≤ 0 % 2 ^ 32 then some fun _ => false else if c % 2 ^ 32 = 2 ^ 31 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == AluOp.apply .fns [x, 0, c]) := rfl
  rw [e1, ite_eq_right (by decide), ite_eq_right hc] at h
  exact beq_iff_eq.1 h

theorem seek_heads : ((List.range 63).all fun j => Nat.beq (headOf (596 + j)) 595) = true := by decide +kernel
theorem heads595 (q : Nat) (h : 595 < q) (h2 : q ≤ 658) : headOf q = 595 := by
  have := List.all_eq_true.1 seek_heads (q - 596) (List.mem_range.2 (by omega))
  rw [show 596 + (q - 596) = q by omega] at this; exact Nat.eq_of_beq_eq_true this

namespace World
/-- A thread is its block, its warp and its lane. -/
theorem lane_is {t u : Thread k} (h1 : t.1 = u.1) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext h1 (Fin.ext (by omega))
/-- What a lane says at a line it has said at the line before of the same meeting's neighbour: its place there is one record back. -/
theorem said_back {t u : Thread k} {m j j' p : Nat} (hm : m + 1 < (W.runs t).length) (hpm : W.Past t (m + 1)) (h1 : W.pc t m = p) (hk : (line p).2.mask.isSome) (hj : j + 1 < (W.runs u).length) (hpj : W.Past u (j + 1)) (h2 : W.pc u j = p) (h3 : (W.st u (j + 1)).meets = (W.st t (m + 1)).meets)
    (hj' : j' < (W.runs u).length) (hpj' : W.Past u j') (h4 : W.pc u j' = p) (h5 : (W.st u j').meets = (W.st t m).meets) : j' = j := by
  have a1 := meets_next (by omega) hpm (by rw [h1]; exact hk)
  have a2 := meets_next (by omega) hpj (by rw [h2]; exact hk)
  have mono : ∀ {i j}, i ≤ j → j ≤ (W.runs u).length → (W.st u i).meets ≤ (W.st u j).meets := (W.way u).mono (W.way u).code (W.way u).small
  rcases lt_trichotomy j' j with h | h | h
  · have a3 := meets_next hj' (hpj.mono (by omega)) (by rw [h4]; exact hk)
    have a4 := mono (i := j' + 1) (j := j) h (by omega)
    omega
  · exact h
  · have a4 := mono (i := j + 1) (j := j') h hj'.le
    omega

/-- **The row that a lane takes stands before the least that a lane has left.** -/
theorem row_least (N : Counted W.X) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h1 : headOf p = 595) (h2 : 606 < p) (h3 : p ≤ 658) : W.ρ t i 4900 % 2 ^ 32 ≠ 0 ∧ W.ρ t i 4948 = W.ρ t i 107170 % 2 ^ 32 / (W.ρ t i 4900 % 2 ^ 32) ∧ W.ρ t i 4948 + W.ρ t i 107168 ≤ 12542 := by
  have T := W.way t
  have hl : p < len := hpc ▸ T.pc_lt hi
  have hd := (T.at_ (q := 595) hi.le hpc hl h1.le (by omega))
  -- the places of 600, 601 and 606
  obtain ⟨m0, m0', m0p, v0⟩ := ans_seen W hi hpc (q := 600) (by omega) (by omega)
  obtain ⟨m1, m1', m1p, v1⟩ := ans_seen W hi hpc (q := 601) (by omega) (by omega)
  obtain ⟨m6, m6', m6p, v6⟩ := ans_seen W hi hpc (q := 606) (by omega) (by omega)
  have e01 : i - (p - 601) = i - (p - 600) + 1 := by have := (T.at_ (q := 600) hi.le hpc hl (by omega) (by omega)).1; omega
  have keep : ∀ {q : Nat}, 595 < q → q < p → ∀ v, 100000 ≤ v → W.ρ t (i - (p - q)) v = W.ρ t i v := fun {q} a b v hv => by
    have g1 := (at_head W hi.le hpc hl h1 (by omega)).2 v (.inl hv)
    obtain ⟨n1, n2, n3, -⟩ := T.at_ (q := q) hi.le hpc hl (by omega) b
    have g2 := (at_head W n3.le n2 (by omega) (q := 595) (by rw [heads595 q a (by omega)]) (by omega)).2 v (.inl hv)
    rw [g1, g2]; congr 1; omega
  -- the test at 604
  have c := T.passed1 (i := i) (p := p) (q := 604) (r := 452) (u := 6487) hi.le hpc hl (by omega) (by omega) line604.1 line604.2 (by simp only [Term.avoids, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  simp only [Term.eval, op_ge, op_mul] at c
  obtain ⟨hF, hQ⟩ := quot_num (x := W.ρ t i 107170) (f := W.ρ t i 4900) (l := W.ρ t i 4908) (by intro h; rw [ite_eq_left h] at c; cases c)
  -- the quotient
  have q1 : W.ρ t i 4948 = W.ρ t i 107170 % 2 ^ 32 / (W.ρ t i 4900 % 2 ^ 32) := by
    obtain ⟨n, vs, g1, g2, g3⟩ := alu_gives m6 (hp.mono (by omega)) (by rw [m6p]; exact line606.1)
    have Nx := W.nx (List.getElem?_eq_getElem m6)
    have w1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 443) (by rw [show (W.st t _).pc = 606 from m6p]; exact line606.2.1)
    have w2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 449) (by rw [show (W.st t _).pc = 606 from m6p]; exact line606.2.2)
    simp only [List.mapM_cons, List.mapM_nil, w1, w2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    subst g2
    simp only [Term.eval] at g3
    have w3 : W.ρ t (i - (p - 606)) 4900 = W.ρ t i 4900 := by
      obtain ⟨-, -, -, v0'⟩ := ans_seen W m6 m6p (q := 600) (by decide) (by decide)
      have a1 := v0' 0 (by decide); have a2 := v0 0 (by decide)
      change W.ρ t _ 4900 = _ at a1; change W.ρ t i 4900 = _ at a2
      rw [a1, a2, show i - (p - 606) - (606 - 600) = i - (p - 600) by omega]
    rw [keep (q := 606) (by decide) h2 _ (by decide), w3] at g3
    have := v6 0 (by decide)
    change W.ρ t i 4948 = _ at this
    rw [this, line606.1]
    change ((W.st t _).regs 454).getD 0 = _
    rw [g1, Option.getD_some]; exact div_gives g3 hF
  refine ⟨hF, q1, ?_⟩
  -- somebody has rows left
  have hp0 := hp.mono m0'.le
  have hp1 := hp.mono m1'.le
  obtain ⟨ins, g1, g2⟩ := sum_all m0 hp0 (hp _ m0') (by rw [m0p]; exact line600.1) (by rw [m0p]; exact line600.2)
  obtain ⟨ins', g1', g2'⟩ := sum_all m1 hp1 (hp _ m1') (by rw [m1p]; exact line601.1) (by rw [m1p]; exact line601.2)
  have hF' : W.ρ t i 4900 = reduxOf (.add 32) 0 ins := by
    have := v0 0 (by decide); change W.ρ t i 4900 = _ at this
    rw [this, line600.1]; change ((W.st t _).regs 449).getD 0 = _; rw [g1]; rfl
  have hL' : W.ρ t i 4908 = reduxOf (.min 32 false) 4294967295 ins' := by
    have := v1 0 (by decide); change W.ρ t i 4908 = _ at this
    rw [this, line601.1]; change ((W.st t _).regs 450).getD 0 = _; rw [g1']; rfl
  obtain ⟨q, u, i1, a1, a2, a3, a4, a5, a6, a7, a8⟩ : ∃ (q : Fin 32) (u : Thread k) (i1 : Nat), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q.val ∧ i1 < (W.runs u).length ∧ W.Past u i1 ∧ (W.st u i1).meets = (W.st t (i - (p - 600))).meets ∧ W.pc u i1 = 600 ∧ W.ρ u i1 107169 % 2 ^ 32 ≠ 0 := by
    by_contra hno
    refine hF ?_
    rw [hF', redux_zero fun q => ?_]
    · rfl
    obtain ⟨n, ⟨u, i1, d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := g2 q
    rw [d9, d8]
    have : W.ρ u i1 107169 % 2 ^ 32 = 0 := by_contra fun h => hno ⟨q, u, i1, d1, d2, d3, d4, d5, d6, d7.trans m0p, h⟩
    simp only [Term.eval, op_sel, op_ne, this]; rfl
  obtain ⟨n, ⟨u', i2, d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := g2' q
  obtain rfl : u' = u := lane_is (d1.trans a1.symm) (d2.trans a2.symm) (d3.trans a3.symm)
  have d7 : W.pc u' i2 = 601 := d7.trans m1p
  obtain ⟨n0, n0', n0p, -⟩ := ans_seen W d4 d7 (q := 600) (by decide) (by decide)
  obtain ⟨j, rfl⟩ : ∃ j, i2 = j + 1 := ⟨i2 - 1, by omega⟩
  have hj : W.pc u' j = 600 := by have := n0p; rwa [show j + 1 - (601 - 600) = j by omega] at this
  rw [e01] at d6 hp1 m1
  obtain rfl := said_back m1 hp1 m0p (by rw [line600.1]; rfl) d4 d5 hj d6 a4 a5 a7 a6
  have k1 : W.ρ u' (i1 + 1) 107169 = W.ρ u' i1 107169 := by_contra fun h => by
    have := head_change W a4 (by decide) (show onlyAt 107169 595 = true from seek_vars (107169, 595) (by simp)) h
    rw [d7] at this; cases this
  have k2 : W.ρ u' (i1 + 1) 107168 = W.ρ u' i1 107168 := by_contra fun h => by
    have := head_change W a4 (by decide) (show onlyAt 107168 595 = true from seek_vars (107168, 595) (by simp)) h
    rw [d7] at this; cases this
  have k3 := same_at a1 a2 m0 a4 hp0 a5 (a7.trans m0p.symm) (by rw [m0p, line600.1]; rfl) a6 shared_past
  rw [keep (q := 600) (by decide) (by omega) _ (by decide)] at k3
  have least := redux_least (e := 4294967295) d9
  rw [← hL', d8] at least
  obtain ⟨f1, f2⟩ := left_low N i1 a4.le a5
  have f3 := (f1 107169 (by simp)).1
  simp only [Term.eval, op_sel, op_eq, k1] at least
  rw [ite_eq_right (show ¬W.ρ u' i1 107169 % 2 ^ 32 = 0 % 2 ^ 32 from a8), ite_eq_left rfl] at least
  have least : W.ρ t i 4908 ≤ W.ρ u' i1 107169 := least.trans (Nat.mod_le _ _)
  rcases f2 with f2 | f2
  · rw [f2] at a8; exact absurd rfl a8
  · rw [q1, k3]; omega

/-- **The rank that a lane takes is one of the eight.** -/
theorem rank_in (N : Counted W.X) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h1 : headOf p = 595) (h2 : 614 < p) (h3 : p ≤ 658) : rankT.eval (W.ρ t i) ≤ 7 := by
  have T := W.way t
  have hl : p < len := hpc ▸ T.pc_lt hi
  obtain ⟨m0, m0', m0p, v0⟩ := ans_seen W hi hpc (q := 610) (by omega) (by omega)
  obtain ⟨m4, m4', m4p, v4⟩ := ans_seen W hi hpc (q := 614) (by omega) (by omega)
  obtain ⟨ins, g1, g2⟩ := vote_all m0 (hp.mono m0'.le) (hp _ m0') (by rw [m0p]; exact line610.1) (by rw [m0p]; exact line610.2)
  obtain ⟨v, hv⟩ := ballot_low (ins := ins) fun q hq => by
    obtain ⟨n, ⟨u, i1, d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := g2 q
    have := ((left_low N i1 d4.le d5).1 107169 (by simp)).2 (by omega)
    rw [d9, d8]
    simp only [Term.eval, op_ne, this]; rfl
  have hB : W.ρ t i 4980 = ∑ q, if v q then 2 ^ q.val else 0 := by
    have := v0 0 (by decide); change W.ρ t i 4980 = _ at this
    rw [this, line610.1]; change ((W.st t _).regs 458).getD 0 = _; rw [g1]; exact hv
  simp only [rankT, Term.eval, op_sel, op_lt, hB, Arith.popc_ballot]
  generalize hx : AluOp.apply (.sub 32) [W.ρ t i 107170, AluOp.apply (.mulLo 32) [W.ρ t i 4948, W.ρ t i 4900]] = x
  have hc : (Finset.univ.filter fun q : Fin 8 => v q).card ≤ 8 := (Finset.card_filter_le _ _).trans (by simp)
  by_cases hk : x % 2 ^ 32 < (Finset.univ.filter fun q : Fin 8 => v q).card % 2 ^ 32
  swap
  · rw [ite_eq_right hk, ite_eq_left rfl]; exact Nat.zero_le _
  rw [ite_eq_left hk, ite_eq_right (by decide)]
  have hk : x % 2 ^ 32 < (Finset.univ.filter fun q : Fin 8 => v q).card := by omega
  obtain ⟨n, vs, g3, g4, g5⟩ := alu_gives m4 (hp.mono (by omega)) (by rw [m4p]; exact line614.1)
  have Nx := W.nx (List.getElem?_eq_getElem m4)
  have w1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 458) (by rw [show (W.st t _).pc = 614 from m4p]; exact line614.2.1)
  have w2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 461) (by rw [show (W.st t _).pc = 614 from m4p]; exact line614.2.2)
  have w3 : (W.st t (i - (p - 614))).val (env k t) (.imm 0) = some 0 := rfl
  simp only [List.mapM_cons, List.mapM_nil, w1, w2, w3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g4
  have same : ∀ {q : Nat}, 595 < q → q < 614 → W.ρ t (i - (p - 614)) (ans q 0) = W.ρ t i (ans q 0) := fun {q} a b => by
    obtain ⟨-, -, -, z1⟩ := ans_seen W m4 m4p (q := q) (by rw [heads595 614 (by decide) (by decide)]; omega) b
    obtain ⟨-, -, -, z2⟩ := ans_seen W hi hpc (q := q) (by omega) (by omega)
    rw [z1 0 (by decide), z2 0 (by decide), show i - (p - 614) - (614 - q) = i - (p - q) by omega]
  have kv : W.ρ t (i - (p - 614)) 107170 = W.ρ t i 107170 := by
    have g1 := (at_head W hi.le hpc hl h1 (by omega)).2 107170 (.inl (by decide))
    have g2 := (at_head W m4.le m4p (by decide) (q := 595) (heads595 614 (by decide) (by decide)) (by decide)).2 107170 (.inl (by decide))
    rw [g1, g2]; congr 1; omega
  subst g4
  have s1 : W.ρ t (i - (p - 614)) 4980 = W.ρ t i 4980 := same (q := 610) (by decide) (by decide)
  have s2 : W.ρ t (i - (p - 614)) 4948 = W.ρ t i 4948 := same (q := 606) (by decide) (by decide)
  have s3 : W.ρ t (i - (p - 614)) 4900 = W.ρ t i 4900 := same (q := 600) (by decide) (by decide)
  simp only [Term.eval, s1, s2, s3, kv, hx, op_add, hB] at g5
  have e1 : (x + 1) % 2 ^ 32 = x % 2 ^ 32 + 1 := by omega
  rw [e1] at g5
  have := v4 0 (by decide); change W.ρ t i 5012 = _ at this
  rw [this, line614.1]; change ((W.st t _).regs 462).getD 0 ≤ _
  rw [g3, Option.getD_some, fns_gives g5 (by omega), (Arith.fns_ballot v _ (by omega) hk).1]
  omega

/-! ## The row word -/

theorem _root_.Lachesis.MegaMoeEightGpus.line623 : rd (bankAt 623) (.disp 470 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) rankT) (.lit 17280) rowT) (.lit 4))) (.lit 21140224)) 64 0) ∧
    headOf 623 = 595 ∧ domOk 571 [(572, 782), (6487, 6492)] = true ∧ ((List.range len).all fun p => !ownBy p 106400 || Nat.beq p 570) = true := by decide +kernel
theorem _root_.Lachesis.MegaMoeEightGpus.adr623 {B e r s : Nat} (hB : B + At.size ≤ 2 ^ 64) (he : e % 2 ^ 32 ≤ 47) (hr : r ≤ 7) (hs : s ≤ 17279) : ((B + ((e * 2 ^ 3 % 2 ^ 32 + r) % 2 ^ 32 * 17280 + s) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 = B + At.slot (e % 2 ^ 32) r s := by
  unfold At.size at hB; unfold At.slot
  rw [show (e * 2 ^ 3 % 2 ^ 32 + r) % 2 ^ 32 = 8 * (e % 2 ^ 32) + r by omega, show ((8 * (e % 2 ^ 32) + r) * 17280 + s) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32) = 4 * ((8 * (e % 2 ^ 32) + r) * 17280 + s) by omega, Nat.mod_eq_of_lt (show B + 4 * ((8 * (e % 2 ^ 32) + r) * 17280 + s) < 2 ^ 64 by omega)]
  omega
/-- **What a lane waits for at 623**: a word of its rank's table of rows, not 0, and the answer is what its last read has found. -/
theorem heard623 (N : Counted W.X) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 623) : ∃ (o : Nat) (e : W.E) (n : Nat) (c : Cond), (21140224 ≤ o ∧ o + 4 ≤ 47682304 ∧ o % 4 = 0) ∧ (W.st t i).val (env k t) (.disp 470 64 0) = some (C.buffer k.r k.r + o) ∧
    W.H.ev e = .own t (t, i) 1 (.acc ⟨bytesOf k k.r o 4, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩) ∧ n % 2 ^ 32 ≠ 0 ∧ W.ρ t (i + 1) (ans 623 0) = n % 2 ^ 32 := by
  have hp0 := hp.mono (Nat.le_succ i)
  obtain ⟨o623, h623, x623⟩ := line623
  have hr := rank_in N hi hp0 hpc h623 (by decide) (by decide)
  have hs : rowT.eval (W.ρ t i) ≤ 17279 := by
    have := (row_least N hi hp0 hpc h623 (by decide) (by decide)).2.2
    simp only [rowT, Term.eval, op_add]
    exact (Nat.mod_le _ _).trans (by omega)
  have he : W.ρ t i 106400 % 2 ^ 32 ≤ 47 := by
    have T := W.way t
    obtain ⟨j, h1, h2, h3⟩ := T.since_dom x623.1 hi.le (by rw [show (W.st t i).pc = 623 from hpc]; decide) (by change W.pc t i < tlen; rw [hpc]; decide)
    have h2 : W.pc t j = 571 := h2
    have h4 := (took_br (W := W) (by omega) h2 line588.2.2.2.2.2.1 line588.2.2.2.2.2.2).2 fun h => by
      have := h3 (j + 1) (by omega) (by omega); rw [show (W.st t (j + 1)).pc = 782 from h] at this; cases this
    have h5 : W.ρ t i 106400 = W.ρ t j 106400 := T.hold (H := 570) (fun q hq ho => by
      have := List.all_eq_true.1 x623.2 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) h1.le hi.le fun m a b c => by
        have := h3 m a b; rw [show (W.st t m).pc = 570 from c] at this; cases this
    simp only [Term.eval, op_gt] at h4
    rw [h5]
    by_contra h6
    rw [ite_eq_left (by omega)] at h4; cases h4
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hB := (W.set.buf_low W.set.gpu)
  have ha := rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st t i).pc = 623 from hpc]; exact o623)
  generalize hr' : rankT.eval (W.ρ t i) = r at hr
  generalize hs' : rowT.eval (W.ρ t i) = s at hs
  simp only [Term.eval, hr', hs', op_mad, op_add, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), buf_at hi.le hp0 (by omega) (by unfold tlen; omega)] at ha
  rw [adr623 hB.1 he hr hs, show (0 : Int) = ((0 : Nat) : Int) from rfl, ofInt_add, Nat.add_zero, Nat.mod_eq_of_lt (by unfold At.slot; unfold At.size at hB; omega)] at ha
  have ho : 21140224 ≤ At.slot (W.ρ t i 106400 % 2 ^ 32) r s ∧ At.slot (W.ρ t i 106400 % 2 ^ 32) r s + 4 ≤ 47682304 ∧ At.slot (W.ρ t i 106400 % 2 ^ 32) r s % 4 = 0 := by unfold At.slot; omega
  generalize At.slot (W.ρ t i 106400 % 2 ^ 32) r s = o at ha ho
  have hby := W.set.bytes_buf t (q := k.r) (o := o) (w := 4) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) ho.2.2
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans l623
  have hv := poll_valid hi hp0 (by omega) hl ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.size; omega, by have := hB.2; omega, by decide⟩
  obtain ⟨e, n, c, h2, h4, h3⟩ := poll_over hi hp hl (by simp) ha hby hv
  refine ⟨o, e, n, c, ho, ha, h2, fun h => ?_, ?_⟩
  · have h7 : AluOp.apply (.setp .eq 32 false) [n, 0] = 0 := by
      simpa [iter, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, guard] using h4
    rw [op_eq, ite_eq_left (by rw [h]; rfl)] at h7; cases h7
  · rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, l623]
    change ((W.st t (i + 1)).regs 471).getD 0 = _
    rw [h3]
    simp [iter, runBody, TState.val, TState.set, AluOp.arity, AluOp.unspec, guard]
/-- **That word is a row's.** -/
theorem row623 (N : Counted W.X) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 623) : 1 ≤ W.ρ t (i + 1) (ans 623 0) ∧ W.ρ t (i + 1) (ans 623 0) ≤ 12288 := by
  obtain ⟨o, e, n, c, ho, -, h2, h3, h4⟩ := heard623 N hi hp hpc
  rw [h4]; exact ⟨Nat.pos_of_ne_zero h3, row_low W.set.gpu ho.2.2 ⟨ho.1, ho.2.1⟩ h2⟩

theorem _root_.Lachesis.MegaMoeEightGpus.dom623 : domOk 623 [(624, 723)] = true := by decide +kernel
/-- **What a turn goes by is a row's word** (`Near`). -/
theorem near (N : Counted W.X) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : Near W t i := by
  intro x hx
  simp only [nearAt, nears, List.filterMap_cons, List.filterMap_nil] at hx
  split at hx
  · cases hx
  rename_i y hy
  rw [List.mem_singleton] at hx; subst hx
  cases hr : (Nat.ble 624 (W.pc t i) && Nat.blt (W.pc t i) 723) <;> rw [hr] at hy
  · cases hy
  cases hy
  obtain ⟨j, h1, h2, h3⟩ := W.given_at (K := 623) dom623 (by decide) hi (by simpa [within] using hr) (by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hr; unfold tlen; omega) (n := 0) (x := 471) (by rw [l623]; rfl) (by decide)
  have hj : j < (W.runs t).length := by omega
  have h4 := row623 N hj (hp.mono h1) h2
  have h5 : W.ρ t (j + 1) (ans 623 0) = ((W.st t (j + 1)).regs 471).getD 0 := by
    rw [ans_is W hj (by decide) (by rw [h2]; decide), h2, l623]; rfl
  rw [h5, ← h3] at h4
  exact inIv_of (starts_ok W t) h4.1 h4.2 Nat.modEq_one
end World
end Lachesis.MegaMoeEightGpus
