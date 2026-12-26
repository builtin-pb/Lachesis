import Kernels.MegaMoeEightGpus.Pick3

/-! # What a look-up tells -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Behind a claim nothing is heard until the loop begins again. -/
theorem still_behind : ((List.range 94).all fun j => quiet 1 (2848 + j)) = true ∧ ((List.range 98).all fun j => quiet 1 (2995 + j)) = true ∧ ((List.range 27).all fun j => quiet 0 (1184 + j)) = true ∧ ((List.range 27).all fun j => quiet 2 (3188 + j)) = true := by decide +kernel
theorem quiet_in {m a n p : Nat} (h : ((List.range n).all fun j => quiet m (a + j)) = true) (h1 : a ≤ p) (h2 : p < a + n) : quiet m p = true := by
  have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
  rwa [show a + (p - a) = p by omega] at this

/-- **Behind its jump a claim's numbers are those of the last ticket heard.** -/
theorem Cl.Fit.last {c : Cl} {t : Thread k} {M : Nat} {E : Prop} (F : c.Fit W t M E) {K u : Nat} {D : List (Nat × Nat)} (O : c.On K u D) (hq : ∀ p, c.q ≤ p ∧ p ≤ K ∨ within D p = true → quiet c.m p = true) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within D (W.pc t i) = true) :
    ∃ l x a, W.tickets t c.m i = l ++ [(c.two, x, a)] ∧ x < 2 ∧ a < M ∧ W.ρ t i c.bl = a / wide_ c.two ∧ W.ρ t i c.sl = sliceOf c.two x a := by
  obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F.behind O hi hp hl hin
  obtain ⟨d, h6, h7⟩ := h2.asks
  obtain ⟨⟨l, rfl⟩, -⟩ := h7.last
  refine ⟨W.tickets t c.m i0 ++ l, x, a, ?_, h2.low.1, h2.low.2, h4, h5⟩
  rw [tickets_same h1.le fun y a b => hq _ (h3 y a b.le), h6, List.append_assoc]

theorem ballot_one : ∀ e : Fin 32, ((List.finRange 32).filter fun k => decide (k = e)).foldl (fun a k => a + 2 ^ k.val) 0 = 2 ^ e.val := by decide +kernel
theorem lowest : ∀ e < 32, AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [2 ^ e]] = e := by decide +kernel
theorem ballot_is {ins : Offers} (e : Fin 32) (h : ∀ q, (ins q).any (·.arg != 0) = decide (q = e)) : voteOf .ballot ins = 2 ^ e.val := by
  unfold voteOf
  rw [show (fun k => (ins k).any (·.arg != 0)) = fun k => decide (k = e) from funext h]
  exact ballot_one e
theorem ballot_no {ins : Offers} (h : ∀ q, (ins q).any (·.arg != 0) = false) : voteOf .ballot ins = 0 := by
  unfold voteOf
  rw [show (fun k => (ins k).any (·.arg != 0)) = fun _ => false from funext h]
  simp
theorem and_bits (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] : (((if a then 1 else 0) &&& ((if b then 1 else 0) &&& (if c then 1 else 0)) % 2 ^ 1) % 2 ^ 1 ≠ 0) ↔ a ∧ b ∧ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

/-- **What the words say of block `b`**: its expert, its place among the expert's, its rows. -/
def CutAt (k : Job) (C : Calls) (b e q r : Nat) : Prop := e < 48 ∧ q < blk (rowsFor k C e) ∧ b = blocksTo k C e + q ∧ r = Arith.tall (rowsFor k C e) q
/-- The expert whose blocks hold block `b`. -/
def Has_ (k : Job) (C : Calls) (b e : Nat) : Prop := e < 48 ∧ off (rowsX k C) e ≤ b ∧ b < off (rowsX k C) (e + 1)
theorem has_one {b e e' : Nat} (h : off (rowsX k C) e ≤ b ∧ b < off (rowsX k C) (e + 1)) (h' : off (rowsX k C) e' ≤ b ∧ b < off (rowsX k C) (e' + 1)) : e = e' := by
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · have := off_mono (N := rowsX k C) (show e + 1 ≤ e' by omega); omega
  · exact h1
  · have := off_mono (N := rowsX k C) (show e' + 1 ≤ e by omega); omega
theorem has_some {b : Nat} (h : b < expertBlks k C) : ∃ e, Has_ k C b e := by
  obtain ⟨e, he, b', hb, rfl⟩ := block_of (N := rowsX k C) (by rw [offX k C le_rfl]; exact h)
  exact ⟨e, he, Nat.le_add_right .., by rw [off_succ]; omega⟩

namespace World
variable {L : Lk}
/-- The ticket's block is the same for all lanes of the warp, and is one of the experts'. -/
theorem tile_same (S : Sums W) (h : L ∈ looks) {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i ≤ (W.runs t).length) (hi' : i' ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (h1 : L.hd ≤ W.pc t i ∧ W.pc t i < L.q) (h2 : L.hd ≤ W.pc u i' ∧ W.pc u i' < L.q) (hn : (W.st t i).meets = (W.st u i').meets) :
    W.ρ t i L.b = W.ρ u i' L.b ∧ W.ρ t i L.b < expertBlks k C := by
  have key : ∀ {c : Cl} {K v : Nat} {D : List (Nat × Nat)}, c.On K v D → c.m = 1 → (∀ v : Thread k, c.Fit W v (Arith.lim (expertBlks k C) c.two) (2 * Arith.lim (expertBlks k C) c.two < 148)) → (∀ p, c.q ≤ p ∧ p ≤ K ∨ within D p = true → quiet c.m p = true) → c.bl = L.b →
      (∀ p, L.hd ≤ p → p < L.q → within D p = true) → W.ρ t i L.b = W.ρ u i' L.b ∧ W.ρ t i L.b < expertBlks k C := fun {c K v D} O hm1 F hq hb hD => by
    obtain ⟨l, x, a, a1, a2, a3, a4, -⟩ := (F t).last O hq hi hp (lk_low h h1.2) (hD _ h1.1 h1.2)
    obtain ⟨l', x', a', b1, b2, b3, b4, -⟩ := (F u).last O hq hi' hp' (lk_low h h2.2) (hD _ h2.1 h2.2)
    have e := tickets_mate (m := c.m) hm hi hi' hp hp' hn
    rw [a1, b1] at e
    have e := List.append_inj_right' e rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at e
    rw [hb] at a4 b4
    refine ⟨by rw [a4, b4, e.2], ?_⟩
    rw [a4]; rw [lim_wide] at a3
    exact Nat.div_lt_of_lt_mul a3
  have inn : ∀ {a b p : Nat}, a ≤ p → p < b → within [(a, b)] p = true := fun h1 h2 => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩
  have ins : ∀ {a b p : Nat}, within [(a, b)] p = true → a ≤ p ∧ p < b := fun h => by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using h
  have qB : ∀ p, clB.q ≤ p ∧ p ≤ 2849 ∨ within [(2850, 2942)] p = true → quiet clB.m p = true := fun p h => by
    have : 2848 ≤ p ∧ p < 2942 := by
      rcases h with h | h
      · exact ⟨h.1, by omega⟩
      · have := ins h; omega
    exact quiet_in still_behind.1 this.1 (by omega)
  have qC : ∀ p, clC.q ≤ p ∧ p ≤ 3004 ∨ within [(3005, 3093)] p = true → quiet clC.m p = true := fun p h => by
    have : 2995 ≤ p ∧ p < 3093 := by
      rcases h with h | h
      · exact ⟨h.1, by omega⟩
      · have := ins h; omega
    exact quiet_in still_behind.2.1 this.1 (by omega)
  have hL := h
  simp only [looks, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact key onB rfl (fun _ => fitB S) qB rfl fun p a b => inn a (Nat.lt_of_lt_of_le b (by decide))
  · exact key onB rfl (fun _ => fitB S) qB rfl fun p a b => inn (Nat.le_trans (by decide) a) (Nat.lt_of_lt_of_le b (by decide))
  · exact key onC rfl (fun _ => fitC S) qC rfl fun p a b => inn a (Nat.lt_of_lt_of_le b (by decide))
  · exact key onC rfl (fun _ => fitC S) qC rfl fun p a b => inn (Nat.le_trans (by decide) a) (Nat.lt_of_lt_of_le b (by decide))

/-- A lane's number, and the blocks before its expert's. -/
theorem lane_nums (S : Sums W) (h : L ∈ looks) {u : Thread k} {j : Nat} (hj : j < (W.runs u).length) (hp : W.Past u j) (h1 : L.s + 14 < W.pc u j) (h2 : W.pc u j < L.q) :
    L.me.eval (W.ρ u j) = L.d + ln u ∧ L.low.eval (W.ρ u j) = off (rowsX k C) (L.d + ln u) := by
  have hln : W.ρ u j 2 = ln u := ln_num hj.le
  have h32 := ln_lt u
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, o9⟩ := look_in L h
  have hd : L.d = 0 ∨ L.d = 32 := by omega
  constructor
  · unfold Lk.me
    rcases hd with d0 | d0 <;> rw [d0]
    · rw [ite_eq_left rfl]; change W.ρ u j 2 = _; rw [hln, Nat.zero_add]
    · rw [ite_eq_right (by decide)]; simp only [Term.eval, op_add, hln]; omega
  · have e1 := tops S h hj hp h1 h2
    have e2 := blkT_eval (knows S h hj.le hp (by omega) (by omega)) (rowsX_le W.set _)
    have e3 := off_succ (N := rowsX k C) (L.d + ln u)
    have e4 := off_top (C := C) W.set (L.d + ln u + 1)
    change AluOp.apply (.sub 32) [L.top.eval (W.ρ u j), (blkT L.v).eval (W.ρ u j)] = _
    rw [e1, e2, op_sub _ _ _ (by omega)]; omega

/-- **One lane alone has the ticket's block, or none of this look-up.** -/
theorem voted (S : Sums W) (h : L ∈ looks) {t : Thread k} {i e : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = L.V) (he : Has_ k C (W.ρ t i L.b) e) :
    W.ρ t (i + 1) (ans L.V 0) = if L.d ≤ e ∧ e < L.d + 32 then 2 ^ (e - L.d) else 0 := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  obtain ⟨x, a, m, l1, ta, l2, l3⟩ := X.vote
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨ins, g3, g4⟩ := vote_all hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) (by rw [hpc]; exact l2)
  have g := (W.way t).gave hi (k := 0) (r := x) (by rw [show (W.st t i).pc = L.V from hpc, l1]; rfl) (by decide)
  rw [show (W.st t i).pc = L.V from hpc, g3, Option.getD_some] at g
  rw [g]
  -- what each lane says
  have say : ∀ q : Fin 32, (ins q).any (·.arg != 0) = decide (L.d + q.val = e) := fun q => by
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := g4 q
    rw [g5]
    have hu : W.pc u i' = L.V := c7.trans hpc
    obtain ⟨b1, b2⟩ := tile_same S h ⟨c1.symm, c2.symm⟩ hi.le c4.le hpi c5 (by rw [hpc]; omega) (by rw [hu]; omega) c6.symm
    obtain ⟨n1, n2⟩ := lane_nums S h c4 c5 (by rw [hu]; omega) (by rw [hu]; omega)
    have n3 := tops S h c4 c5 (by rw [hu]; omega) (by rw [hu]; omega)
    have n4 := off_top (C := C) W.set (L.d + ln u + 1)
    have n5 := off_mono (N := rowsX k C) (show L.d + ln u ≤ L.d + ln u + 1 by omega)
    have h32 := ln_lt u
    have hdd : L.d ≤ 32 := by have := (look_in L h).2; omega
    have hB := expert_few (C := C) W.set
    have d3 : n ≠ 0 ↔ L.d + ln u < 48 ∧ W.ρ t i L.b < off (rowsX k C) (L.d + ln u + 1) ∧ off (rowsX k C) (L.d + ln u) ≤ W.ρ t i L.b := by
      rw [c8, l3]
      change AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [L.me.eval (W.ρ u i'), 48], AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [W.ρ u i' L.b, L.top.eval (W.ρ u i')], AluOp.apply (.setp .ge 32 false) [W.ρ u i' L.b, L.low.eval (W.ρ u i')]]] ≠ 0 ↔ _
      rw [n1, n2, n3, ← b1, op_lt, op_lt, op_ge, op_and, op_and]
      rw [Nat.mod_eq_of_lt (show L.d + ln u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show W.ρ t i L.b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show off (rowsX k C) (L.d + ln u + 1) < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show off (rowsX k C) (L.d + ln u) < 2 ^ 32 by omega), show 48 % 2 ^ 32 = 48 by rfl]
      exact and_bits _ _ _
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, d3, ← c3]
    constructor
    · rintro ⟨-, d5, d6⟩; exact has_one ⟨d6, d5⟩ he.2
    · intro d; have := he.2; rw [← d] at this; exact ⟨by have := he.1; omega, this.2, this.1⟩
  split
  · rename_i hr
    refine ballot_is ⟨e - L.d, by omega⟩ fun q => ?_
    rw [say q, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun h => Fin.ext (by simp only; omega), fun h => by rw [h]; simp only; omega⟩
  · refine ballot_no fun q => ?_
    rw [say q, decide_eq_false_iff_not]; have := q.isLt; omega

theorem _root_.Lachesis.MegaMoeEightGpus.Look.div_is {x y n : Nat} (h : AluOp.gives (.div 32 false) [x, y] n = true) (hy : y % 2 ^ 32 ≠ 0) : n = x % 2 ^ 32 / (y % 2 ^ 32) := by
  have e1 : AluOp.gives (.div 32 false) [x, y] n = (match (if y % 2 ^ 32 = 0 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == x % 2 ^ 32 / (y % 2 ^ 32)) := rfl
  rw [e1, ite_eq_right hy] at h
  exact beq_iff_eq.1 h
/-- What a quotient's line gives. -/
theorem quotient {t : Thread k} {j K x a b v n : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t j = K) (h1 : line K = (none, .alu (.div 32 false) x [.reg a, .reg b])) (h2 : rd (bankAt K) (.reg a) = some (.binary (.add 32) (.binary (.add 32) (.var v) (mostT v)) (.lit 4294967295))) (h3 : rd (bankAt K) (.reg b) = some (mostT v))
    (hn : W.ρ t j v = n) (h98 : n ≤ 98304) : W.ρ t (j + 1) (ans K 0) = (n + max 1 (blk n) - 1) / max 1 (blk n) := by
  have T := W.way t
  obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives hj hp (by rw [hpc]; exact h1)
  have Nx := W.nx (List.getElem?_eq_getElem hj)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg a) (by rw [show (W.st t j).pc = K from hpc]; exact h2)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg b) (by rw [show (W.st t j).pc = K from hpc]; exact h3)
  simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
  have hb : blk n ≤ 513 := by unfold blk; omega
  subst g2
  have e2 := mostT_eval hn h98
  simp only [Term.eval, e2, hn, op_add] at g3
  have g6 := Look.div_is g3 (by omega)
  have g7 := T.gave (i := j) hj (k := 0) (r := x) (by rw [show (W.st t j).pc = K from hpc, h1]; rfl) (by decide)
  rw [show (W.st t j).pc = K from hpc, g1] at g7
  rw [g7, Option.getD_some, g6, Nat.mod_mod, ← ceil_value (by omega)]
  exact congrArg _ (Nat.mod_eq_of_lt (by omega))
/-- **The rows of a full block** of a lane's expert. -/
theorem fulls (S : Sums W) (h : L ∈ looks) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : L.s ≤ W.pc t i) (h2 : W.pc t i < L.q) : (perA L.kk).eval (W.ρ t i) = per (rowsX k C (L.d + ln t)) := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, o9⟩ := look_in L h
  obtain ⟨⟨l1, l2, l3⟩, l4, l5, l6⟩ := div_lines
  have hl := lk_low h h2
  refine perT_eval ?_ (rowsX_le W.set _)
  have inn : ∀ {a b p : Nat}, a ≤ p → p < b → within [(a, b)] p = true := fun h1 h2 => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h1, h2⟩
  rcases o9 with ⟨d0, -, k0⟩ | ⟨d0, -, k0, b0, -⟩
  · rw [k0, d0, Nat.zero_add]
    have low : 2731 ≤ L.s := by
      have hL := h
      simp only [looks, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> decide
    exact since_val dom2730 (by decide) (by decide) hi hp hl (inn (by omega) (by omega)) fun j hj hpj hpc => quotient hj (hpj.mono (Nat.le_succ j)) hpc l1 l2 l3 (knows1 S hj.le (hpj.mono (Nat.le_succ j)) (by rw [hpc]; decide)) (rowsX_le W.set _)
  · rw [k0, d0]
    have low : 2753 ≤ L.s := by
      have hL := h
      simp only [looks, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> decide
    exact since_val dom2752 (by decide) (by decide) hi hp hl (inn (by omega) (by omega)) fun j hj hpj hpc => quotient hj (hpj.mono (Nat.le_succ j)) hpc l4 l5 l6 (knows2 S hj.le (hpj.mono (Nat.le_succ j)) (by rw [hpc]; decide)) (rowsX_le W.set _)

/-- The vote's word and the ticket's block, later in the look-up. -/
theorem voted' (S : Sums W) (h : L ∈ looks) {t : Thread k} {i e : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : L.V < W.pc t i) (h2 : W.pc t i < L.q) (he : Has_ k C (W.ρ t i L.b) e) :
    W.ρ t i (ans L.V 0) = if L.d ≤ e ∧ e < L.d + 32 then 2 ^ (e - L.d) else 0 := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  have hl : W.pc t i < len := by unfold len; omega
  have hh := X.heads _ (by omega) h2
  obtain ⟨b1, b2, b3⟩ := ans_back W hi rfl hl (s := L.V) (by rw [hh]; omega) h1
  obtain ⟨g1, g2, g3, g4⟩ := to_head W hi rfl hl
  obtain ⟨-, -, -, c4⟩ := to_head W (show i - (W.pc t i - L.V) ≤ _ by omega) b2 (by unfold len; omega)
  have hv := X.heads L.V (by omega) (by omega)
  rw [b3]
  have e1 : W.ρ t (i - (W.pc t i - L.V)) L.b = W.ρ t i L.b := by
    rw [c4 _ (.inl o8), g4 _ (.inl o8), hh, hv]; congr 1; omega
  exact voted S h (by omega) (hp.mono b1) b2 (by rw [e1]; exact he)

/-- **What the lane that has the block tells to all**: its expert, the block among the expert's, the rows. -/
theorem tells (S : Sums W) (h : L ∈ looks) {t : Thread k} {i e : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (he : Has_ k C (W.ρ t i L.b) e) (hr : L.d ≤ e ∧ e < L.d + 32) :
    (W.pc t i = L.X → W.ρ t (i + 1) (ans L.X 0) = e) ∧ (W.pc t i = L.X + 1 → W.ρ t (i + 1) (ans (L.X + 1) 0) = W.ρ t i L.b - off (rowsX k C) e) ∧
      (W.pc t i = L.X + 2 → W.ρ t (i + 1) (ans (L.X + 2) 0) = Arith.tall (rowsX k C e) (W.ρ t i L.b - off (rowsX k C) e)) := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  have hpi := hp.mono (Nat.le_succ i)
  have hB := expert_few (C := C) W.set
  have key : ∀ n tm, (n, tm) ∈ [(L.X, L.me), (L.X + 1, L.off), (L.X + 2, L.tall)] → L.X ≤ n → n < L.q → W.pc t i = n → ∃ (u : Thread k) (i' : Nat), i' < (W.runs u).length ∧ W.Past u i' ∧ W.pc u i' = n ∧ L.d + ln u = e ∧ W.ρ u i' L.b = W.ρ t i L.b ∧ W.ρ t (i + 1) (ans n 0) = tm.eval (W.ρ u i') % 2 ^ 32 := fun n tm hn a1 a2 hpc => by
    obtain ⟨x, p, a, b, m, l1, l2, ta, tb, l3, l4, l5, l6⟩ := X.tells n tm hn
    have hv := voted' S h hi.le hpi (by omega) (by omega) he
    rw [ite_eq_left hr] at hv
    have hlane : tb.eval (W.ρ t i) = e - L.d := by
      rw [l6]
      change AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [W.ρ t i (ans L.V 0)]] = _
      rw [hv]; exact lowest _ (by omega)
    obtain ⟨n', ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) l2 (by rw [hpc]; exact l3) (by rw [hpc]; exact l4) (by rw [hlane]; omega)
    rw [hlane] at c3
    have hu : W.pc u i' = n := c7.trans hpc
    obtain ⟨b1, -⟩ := tile_same S h ⟨c1.symm, c2.symm⟩ hi.le c4.le hpi c5 (by rw [hpc]; omega) (by rw [hu]; omega) c6.symm
    refine ⟨u, i', c4, c5, hu, by omega, b1.symm, ?_⟩
    have g := (W.way t).gave hi (k := 0) (r := x) (by rw [show (W.st t i).pc = n from hpc, l1]; rfl) (by decide)
    rw [show (W.st t i).pc = n from hpc, g5, Option.getD_some, c8, l5] at g
    exact g
  have hb32 : W.ρ t i L.b < 2 ^ 32 := by have := off_top (C := C) W.set (e + 1); have := he.2.2; omega
  have hoff : ∀ {u : Thread k} {i' : Nat}, i' < (W.runs u).length → W.Past u i' → L.X ≤ W.pc u i' → W.pc u i' < L.q → L.d + ln u = e → W.ρ u i' L.b = W.ρ t i L.b → L.off.eval (W.ρ u i') = W.ρ t i L.b - off (rowsX k C) e := fun {u i'} c1 c2 c3 c4 c5 c6 => by
    obtain ⟨-, n2⟩ := lane_nums S h c1 c2 (by omega) c4
    change AluOp.apply (.sub 32) [W.ρ u i' L.b, L.low.eval (W.ρ u i')] = _
    rw [n2, c5, c6, op_sub _ _ _ he.2.1]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun hpc => ?_, fun hpc => ?_, fun hpc => ?_⟩
  · obtain ⟨u, i', c1, c2, c3, c4, c5, c6⟩ := key _ _ (.head _) le_rfl (by omega) hpc
    rw [c6, (lane_nums S h c1 c2 (by omega) (by omega)).1, c4]; exact Nat.mod_eq_of_lt (by have := he.1; omega)
  · obtain ⟨u, i', c1, c2, c3, c4, c5, c6⟩ := key _ _ (.tail _ (.head _)) (by omega) (by omega) hpc
    rw [c6, hoff c1 c2 (by omega) (by omega) c4 c5]; exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨u, i', c1, c2, c3, c4, c5, c6⟩ := key _ _ (.tail _ (.tail _ (.head _))) (by omega) (by omega) hpc
    have h1 := hoff c1 c2 (by omega) (by omega) c4 c5
    have h2 := fulls S h c1.le c2 (by omega) (by omega)
    have h3 := knows S h c1.le c2 (by omega) (by omega)
    rw [c4] at h2 h3
    have h4 := rowsX_le (C := C) W.set e
    have h5 := per_is (rowsX k C e)
    have h7 := he.2.2; rw [off_succ] at h7
    have h6 : (W.ρ t i L.b - off (rowsX k C) e) * per (rowsX k C e) ≤ rowsX k C e := by
      have := tall_pos.2 (show W.ρ t i L.b - off (rowsX k C) e < blk (rowsX k C e) by have := he.2.1; omega)
      unfold Arith.tall at this; omega
    rw [c6]
    change AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [W.ρ u i' L.v, AluOp.apply (.mulLo 32) [(perA L.kk).eval (W.ρ u i'), L.off.eval (W.ρ u i')]], (perA L.kk).eval (W.ρ u i')] % 2 ^ 32 = _
    rw [h1, h2, h3, op_mul, Nat.mul_comm, Nat.mod_eq_of_lt (show _ * per (rowsX k C e) < 2 ^ 32 by omega), op_sub _ _ _ h6, op_min, Nat.mod_mod]
    unfold Arith.tall
    generalize (W.ρ t i L.b - off (rowsX k C) e) * per (rowsX k C e) = z at *
    omega
end World
end Lachesis.MegaMoeEightGpus
