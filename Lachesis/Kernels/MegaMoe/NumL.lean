import Kernels.MegaMoe.NumE

/-! # In a run that ends the loops store the scale of each row of a round -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

/-- From `H` to `q` each line has one way on. -/
def lineOk (H q : Nat) : Bool := (List.range (q - H)).all fun j => decide (Warp.succs (H + j) (line (H + j)).1 (line (H + j)).2 = [H + j + 1])
theorem along {H q m J : Nat} (ok : lineOk H q = true) (hm : W.pc t m = H) (hmJ : m ≤ J) (hJ : J < (W.runs t).length) (hZ : ¬(H ≤ W.pc t J ∧ W.pc t J < q)) : ∀ x ≤ q - H, m + x ≤ J ∧ W.pc t (m + x) = H + x := by
  intro x
  induction x with
  | zero => intro _; exact ⟨hmJ, hm⟩
  | succ x ih =>
    intro hx
    obtain ⟨a, b⟩ := ih (by omega)
    have hlt : m + x < J := lt_of_le_of_ne a fun h => hZ (by rw [← h, b]; omega)
    have h1 := of_decide_eq_true (List.all_eq_true.1 ok x (List.mem_range.2 (by omega)))
    refine ⟨hlt, ?_⟩
    rcases (W.way t).goes (i := m + x) (by omega) with h2 | ⟨h2, -⟩
    · have := (W.way t).pc_lt (i := m + x + 1) (by omega)
      rw [h2] at this; exact absurd this (Nat.lt_irrefl _)
    · rw [show (W.st t (m + x)).pc = H + x from b, h1, List.mem_singleton] at h2
      exact h2

/-- The loops: the store, the head, the lane's row, the line that goes round, and the line before the loop. -/
def loopL : List (Nat × Nat × Nat × Nat × Nat) := [(3605, 3590, 144546, 3611, 3589), (4241, 4223, 148384, 4245, 4222), (4880, 4862, 152224, 4884, 4861)]
def loopOk (x : Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (q, H, v, br, pre) => lineOk H q && lineOk H br && decide (predT H = [pre, br]) && (cutOf H).isSome && (List.range len).all (fun p => !ownBy p v || Nat.beq p H) && Nat.blt H q && Nat.blt q br && Nat.blt br 4922 && Nat.ble 24 pre &&
    decide ((v, some (.unary .mov (.unary .mov (.var 2)))) ∈ edge pre H) && decide ((v, some (.unary .mov (.binary (.add 32) (.var v) (.lit 32)))) ∈ edge br H) &&
    (match line br with | (some (r, true), .bra z) => Nat.beq z H && (match look (bankAt br) r with | some c => sameT (strip c) (.binary (.setp .lt 32 false) (.var v) (.lit 8)) | none => false) | _ => false)
theorem loops_ok : (loopL.all loopOk) = true := by decide +kernel

/-- **In a round that has rows each row's scale is stored**: at a loop's store with row `x0` of the round's 40. -/
theorem scaler (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {c n b s r rr x0 : Nat} (hj : Job W c n 1 b s) (hw : wp v = 9 ∨ wp v = 13) (hv : ld v.1 = ld c) (h5 : Posted W c n 5 r) (hrr : rr < 3) (hr : 120 * ((wp v - 8) / 4) + 40 * rr < r) (hx0 : x0 < 40) (hl : ln v = x0 % 32) :
    ∃ i q H vr br pre, (q, H, vr, br, pre) ∈ loopL ∧ loopL[rr]? = some (q, H, vr, br, pre) ∧ i < (W.runs v).length ∧ W.Past v (i + 1) ∧ W.pc v i = q ∧ World.rnd W v i = n + 1 ∧ W.ρ v i vr = x0 := by
  have T := W.way v
  have hw8 : 8 ≤ wp v := by omega
  obtain ⟨m0, m1, a1, a2, a3, a4, a5, a6, a7⟩ := enters_round TN hx hc hj hw8 hv h5 hrr hr
  have sh := List.all_eq_true.1 shuts_ok (ln v) (List.mem_range.2 (ln_lt v))
  rw [Bool.and_eq_true] at sh
  have sh := List.all_eq_true.1 sh.2 (wp v) (by rcases hw with h | h <;> rw [h] <;> decide)
  have shut : ∀ e ∈ [(3582, 3613), (3584, 3625), (3589, 3625), (4217, 4247), (4219, 4260), (4221, 4260), (4856, 4886), (4858, 4899), (4860, 4899)], shutE e.1 e.2 (wp v) (ln v) = true := List.all_eq_true.1 sh
  obtain ⟨-, -, -, -, -, -, k1, k2, k3⟩ := rounds_ok
  obtain ⟨⟨q, H, vr, br, pre⟩, hlp⟩ : ∃ y, loopL[rr]? = some y := ⟨_, List.getElem?_eq_getElem (show rr < loopL.length from hrr)⟩
  have hm := List.mem_of_getElem? hlp
  have ok := List.all_eq_true.1 loops_ok _ hm
  unfold loopOk at ok
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, ble_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩, o12⟩ := ok
  have small : ∀ y ∈ loopL, 100000 ≤ y.2.2.1 ∧ y.2.1 < len ∧ y.2.2.2.2 ≠ 0 ∧ y.2.2.2.1 ≠ y.2.2.2.2 ∧ (Flow.Term.unary .mov (.unary .mov (.var 2))).avoids (ans y.2.2.2.2 0) (ans y.2.2.2.2 8) = true ∧ (Flow.Term.unary .mov (.binary (.add 32) (.var y.2.2.1) (.lit 32))).avoids (ans y.2.2.2.1 0) (ans y.2.2.2.1 8) = true := by decide
  obtain ⟨s1, s2, -, s4, s5, s6⟩ := small _ hm
  dsimp only at s1 s2 s4 s5 s6
  -- the loop's head, from before the loop
  obtain ⟨m, g1, g2, g3, g4⟩ : ∃ m, m0 < m ∧ m ≤ m1 ∧ W.pc v m = H ∧ W.pc v (m - 1) ≠ br := by
    have go : ∀ {A K b1 : Nat} {X : List (Nat × Nat)}, ontoOk A K 4922 [(A, K)] X = true → (∀ e ∈ X, shutE e.1 e.2 (wp v) (ln v) = true) → W.pc v m0 = A → K ≤ b1 → ∃ m, m0 < m ∧ m ≤ m1 ∧ W.pc v m = K ∧ W.pc v (m - 1) ≠ b1 := fun {A K b1 X} h1 h2 h3 h4 => by
      obtain ⟨m, g1, g2, g3, g5⟩ := onto h1 h3 a2 a5 a1.le fun x x1 x2 e he h4 => not_there (h2 e he) (by omega) (a3.mono (by omega)) h4
      refine ⟨m, g1, g2, g3, fun h => ?_⟩
      have := g5 (m - 1) (by omega) (by omega)
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      omega
    rcases (by omega : rr = 0 ∨ rr = 1 ∨ rr = 2) with rfl | rfl | rfl
    · cases hlp; exact go k1 (fun e he => shut e (by revert e; decide)) a4 (by decide)
    · cases hlp; exact go k2 (fun e he => shut e (by revert e; decide)) a4 (by decide)
    · cases hlp; exact go k3 (fun e he => shut e (by revert e; decide)) a4 (by decide)
  have hcnt : ∀ x, m0 ≤ x → x ≤ m1 → World.rnd W v x = n + 1 := fun x x1 x2 => by
    rw [rnd_is hw8] at a6 ⊢
    rw [cnt_same x1 fun y y1 y2 => a7 y y1 (by omega), a6]
  have hold : ∀ {a b}, a ≤ b → b < (W.runs v).length → (∀ x, a < x → x ≤ b → W.pc v x ≠ H) → W.ρ v b vr = W.ρ v a vr := fun {a b} h1 h2 h3 => T.hold (H := H) (fun p hp h => by
    have := List.all_eq_true.1 o5 p (List.mem_range.2 hp)
    rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at this; exact this) s1 h1 h2.le h3
  have hl32 := ln_lt v
  -- its number there is the lane
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at g4
  have hml : m' < (W.runs v).length := by omega
  have hpre : W.pc v m' = pre := by
    have h1 := came_from W hml g3 s2 o4
    rw [o3] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    exact h1.resolve_right g4
  have hv0 : W.ρ v (m' + 1) vr = ln v := by
    rw [edge_far W hml hpre g3 rfl o10 s5]
    simp only [Flow.Term.eval, op_mov]; exact ln_num hml.le
  have hz : ∀ {q'}, q' ≤ 4922 → ¬(H ≤ W.pc v m1 ∧ W.pc v m1 < q') := fun h h' => by rw [a5] at h'; omega
  have A1 := along o1 g3 g2 a2 (hz (by omega))
  have A2 := along o2 g3 g2 a2 (hz (by omega))
  by_cases h32 : x0 < 32
  · obtain ⟨e1, e2⟩ := A1 (q - H) le_rfl
    have hq : W.pc v (m' + 1 + (q - H)) = q := by rw [e2]; omega
    refine ⟨m' + 1 + (q - H), q, H, vr, br, pre, hm, hlp, by omega, a3.mono (by omega), hq, hcnt _ (by omega) e1, ?_⟩
    rw [hold (a := m' + 1) (by omega) (by omega) fun x x1 x2 => ?_, hv0, hl]; · omega
    obtain ⟨-, h⟩ := A1 (x - (m' + 1)) (by omega)
    rw [show m' + 1 + (x - (m' + 1)) = x by omega] at h; omega
  · -- once round
    obtain ⟨e1, e2⟩ := A2 (br - H) le_rfl
    obtain ⟨j, hj⟩ : ∃ j, j = m' + 1 + (br - H) := ⟨_, rfl⟩
    rw [← hj] at e1 e2
    have hbr : W.pc v j = br := by rw [e2]; omega
    have hjm : j < m1 := lt_of_le_of_ne e1 fun h => by rw [h, a5] at hbr; omega
    have hvj : W.ρ v j vr = ln v := by
      rw [hold (a := m' + 1) (by omega) (by omega) fun x x1 x2 => ?_, hv0]
      obtain ⟨-, h⟩ := A2 (x - (m' + 1)) (by omega)
      rw [show m' + 1 + (x - (m' + 1)) = x by omega] at h; omega
    have hback : W.pc v (j + 1) = H := by
      split at o12
      · rename_i r' z hln
        rw [Bool.and_eq_true, Nat.beq_eq] at o12
        obtain ⟨rfl, o12⟩ := o12
        split at o12
        · rename_i c0 hc0
          have hb := (took_br (by omega) hbr hln hc0).2
          by_contra hne
          have := hb hne
          rw [← strip_eval, sameT_eq o12] at this
          simp only [Flow.Term.eval, op_lt, hvj] at this
          rw [ite_eq_left (by omega)] at this; cases this
        · cases o12
      · cases o12
    have hv1 : W.ρ v (j + 1) vr = x0 := by
      rw [edge_far W (by omega) hbr hback rfl o11 s6]
      simp only [Flow.Term.eval, op_mov, op_add, hvj]; omega
    have A3 := along o1 hback (show j + 1 ≤ m1 from hjm) a2 (hz (by omega))
    obtain ⟨f1, f2⟩ := A3 (q - H) le_rfl
    have hq : W.pc v (j + 1 + (q - H)) = q := by rw [f2]; omega
    refine ⟨j + 1 + (q - H), q, H, vr, br, pre, hm, hlp, by omega, a3.mono (by omega), hq, hcnt _ (by omega) f1, ?_⟩
    rw [hold (a := j + 1) (by omega) (by omega) fun x x1 x2 => ?_, hv1]
    obtain ⟨-, h⟩ := A3 (x - (j + 1)) (by omega)
    rw [show j + 1 + (x - (j + 1)) = x by omega] at h; omega
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.scaler
