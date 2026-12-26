import Kernels.MegaMoeEightGpus.Num1
import Kernels.MegaMoeEightGpus.EpiZ5

/-! # In a run that ends a lane stores its row of results -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t v : Thread k} {i j p q x c : Nat} {own : Bool}

/-- Each piece's store is one of the results', for the piece's rows; and the piece for a row of a half. -/
theorem tail_at : ∀ K < 12, ∃ g ∈ tails, g.K = K ∧ ∃ x ∈ outG, x.1 = g.st ∧ x.2.2.2.2.2 = 8 * K := by decide +kernel
/-- The ways out of a round, as far as the piece's from row `c0` on. -/
def exits (K : Nat) : List (Nat × Nat) := outG.filterMap fun x => if 32 * (K / 4) ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 8 * K then (match line x.2.1 with | (some (_, true), .bra q) => some (x.2.1, q) | _ => none) else none
theorem exits_ok : (outG.all fun x => match line x.2.1 with | (some (_, true), .bra q) => !Nat.beq q (x.2.1 + 1) | _ => false) = true := by decide +kernel
theorem walks_ok : (tails.all fun g => ontoOk (testAt true (g.K / 4) + 1) g.st (nextAt true (g.K / 4)) [(testAt true (g.K / 4) + 1, g.st)] (exits g.K)) = true := by decide +kernel

/-- **In a run that ends a lane stores its row of results**, in each piece where the task's block has it. -/
theorem storer (F : Finished W) {c' n b s h : Nat} (J : W.Tasked c' n (kindOf own true) b s) (hw : 8 ≤ wp v) (hv : ld v.1 = ld c') (h5 : W.Posted c' n 5 h) {g : Tail} (hg : g ∈ tails) (hr : owRow (wp v) (ln v) (8 * g.K) < h) :
    ∃ i, i < (W.runs v).length ∧ W.Past v i ∧ W.pc v i = g.st ∧ W.rnd v i = n + 1 := by
  have S := F.totals.toSums
  have hK : g.K < 12 := (Tail.all hg).ord.2.2.2.2.2.2.2.2
  have hwl := W.wp_lt v
  obtain ⟨m0, m1, r2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := enters_round F J (v := v) hw hv h5 (rr := g.K / 4) (by omega) (by unfold owRow at hr; omega)
  obtain ⟨i, g1, g2, g3, -⟩ := onto (List.all_eq_true.1 walks_ok _ hg) a6 (show m1 < _ by omega) (by unfold nextAt; exact a7) a1 fun y y1 y2 e he hpe hq => by
    unfold exits at he
    obtain ⟨⟨p0, br, l0, H0, v0, c0⟩, hm, he⟩ := List.mem_filterMap.1 he
    split at he
    swap; · cases he
    rename_i hcc
    dsimp only at hcc he
    have ok := List.all_eq_true.1 exits_ok _ hm
    dsimp only at ok
    split at he
    swap; · cases he
    rename_i gd q0 hln
    cases Option.some.inj he
    dsimp only at hpe hq
    rw [hln] at ok
    have k1 : q0 ≠ br + 1 := fun h => by simp [h] at ok
    have hyl : y < (W.runs v).length := by omega
    have hpy : W.Past v y := a4.mono (by omega)
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := outs_plain _ hm
    simp only at p1 p2 p3 p4 p5 p6 p7 p8
    have ok1 := List.all_eq_true.1 outs_ok1 _ hm
    simp only [outOk1, Bool.and_eq_true] at ok1
    have ok1 := ok1.2
    rw [hln] at ok1
    obtain ⟨tm, hlk, hsm⟩ := (Option.any_eq_true _ _).1 ok1
    have h9 := (took_br hyl hpe hln hlk).1 (by rw [hq]; exact k1)
    rw [← full_eval hyl hpe tm, sameT_eq hsm, strip_eval] at h9
    have hrng : 24 ≤ W.pc v y ∧ W.pc v y < 6503 := by rw [hpe]; omega
    simp only [noRowT, Flow.Term.eval, owRowT_eval (who_num hyl.le hpy hrng).2 ⟨hw, hwl⟩ (ln_num hyl.le) (ln_lt v) p7, op_ge] at h9
    have h9 := ite10 h9
    obtain ⟨n', l1, l2, l3, l4, -⟩ := load_rows S hw hyl hpy (.inl (by rw [hpe]; omega))
    rw [a9 y (by omega) (by omega)] at l1
    obtain rfl : n' = n := by omega
    have h10 := post_pair S l2 h5 hv
    unfold owRow at hr h9
    have := ln_lt v
    omega
  have hlt : i < m1 := lt_of_le_of_ne g2 fun h => by
    rw [h, a7] at g3
    have h1 : ∀ g ∈ tails, (if g.K / 4 = 2 then roundEnd true else testAt true (g.K / 4 + 1)) ≠ g.st := by decide
    exact h1 _ hg g3
  exact ⟨i, by omega, a4.mono (by omega), g3, a9 i (by omega) (by omega)⟩

/-- **Whoever sits at a place of the ring stands there.** -/
theorem Sits.stood (F : Finished W) (A : Sits W false p q x c) : Stood W p q x c := by
  obtain ⟨t, i, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := A
  obtain ⟨e, he, z, hz, q1, s, a1, a2, a3, b2, -, b4, r, hr, b5⟩ := known_at F.totals.toSums F.totals.count F.lone F.slots h1 h2 (by omega)
  obtain ⟨c1, c2, c3⟩ := rows_most W.set hr
  have hx : r.1 < k.rows := by
    simp only [Calls.places, Finset.mem_filter, Finset.mem_product, Finset.mem_range, W.set.rows, Option.getD_some] at hr
    exact hr.1.1
  obtain ⟨e1, e2⟩ : r.1 = x ∧ r.2 = c := by omega
  have e3 : q1.val = q := by omega
  subst e1 e2 e3
  exact ⟨⟨q1.isLt, hx, c2⟩, e, he, c3, z, hz, h4.symm.trans a2, s, by rw [a3], by rw [a3], by rw [← b5]; exact b4⟩
/-- One row and copy stands at a place. -/
theorem Stood.who (V : W.X.Posted (Run.slots C)) {q' x' c' : Nat} (h : Stood W p q x c) (h' : Stood W p q' x' c') : q = q' ∧ x = x' ∧ c = c' := by
  obtain ⟨⟨-, -, l1⟩, e, he, -, z, hz, h2, s, h3, h4, h5⟩ := h
  obtain ⟨⟨-, -, l2⟩, e', he', -, z', hz', h2', s', h3', h4', h5'⟩ := h'
  obtain ⟨rfl, rfl⟩ := Arith.spot_inj hz hz' (h2.symm.trans h2')
  have e1 : q = q' := h3.symm.trans h3'
  have e2 : s = s' := h4.symm.trans h4'
  subst e1 e2
  have := h5.one V h5'
  omega
end Lachesis.MegaMoeEightGpus.Num
