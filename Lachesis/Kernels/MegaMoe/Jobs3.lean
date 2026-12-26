import Kernels.MegaMoe.Jobs2

/-! # What a round of the scheduler comes to

By the ticket that its lanes heard: a task, whose words are the ticket's, or the end. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Of a shuffle that tells a ticket: how many slices a block of rows has, the kind of the task, and whether the queue is the other. -/
def wd (s : Nat) : Nat := if s ≤ 1310 then 8 else 4
def kd (s : Nat) : Nat := if s ≤ 1310 then 1 else 2
def oth (s : Nat) : Nat := if s = 1310 ∨ s = 2613 then 1 else 0
/-- The slice that ticket `T` stands for. -/
def slice (s c T : Nat) : Nat := wd s * ((c / 2 + oth s) % 2) + T % wd s

theorem fold_is : ∀ (l : List Nat) (a : Nat), a + l.sum < 2 ^ 32 → l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a = a + l.sum
  | [], a, _ => by simp
  | x :: l, a, h => by
    simp only [List.foldl_cons, List.sum_cons] at h ⊢
    rw [op_add, Nat.mod_eq_of_lt (by omega), fold_is l _ (by omega)]; omega

namespace World
variable {N : Nat → Nat}

/-- **The number of blocks of rows**, as the scheduler's lanes add it up. -/
theorem sum_is (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < len) (hr : within [(1214, 1367), (2580, 2700)] (W.pc t i) = true) : W.ρ t i 9804 = sumTo N 32 := by
  have T := W.way t
  obtain ⟨j, j1, hpc, j3⟩ := T.since_dom d1213 hi hr hl
  have hj : j < (W.runs t).length := by omega
  have hpj : W.Past t j := hp.mono (by omega)
  obtain ⟨ins, g1, g2⟩ := sum_all hj hpj (hp j j1) (by rw [show W.pc t j = 1213 from hpc]; exact line1213.1) (by rw [show W.pc t j = 1213 from hpc]; exact line1213.2)
  have h1 := T.gave hj (k := 0) (r := 903) (by rw [hpc, line1213.1]; rfl) (by decide)
  rw [hpc, g1, Option.getD_some] at h1
  have h2 := T.hold_ans (K := 1213) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := j3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 1213 0) = _
  rw [h2, h1]
  have hB := sum_blk TN.small
  have g3 : ∀ q : Fin 32, (ins q).map (·.arg) = some (blk (nOf N q.val)) := fun q => by
    obtain ⟨n, ⟨u, i', -, -, d3, d4, d5, -, d7, d8⟩, d9⟩ := g2 q
    have hq := sumTo_mono N (show q.val + 1 ≤ 32 from q.isLt)
    have : sumTo N (q.val + 1) = sumTo N q.val + blk (nOf N q.val) := rfl
    rw [d9, d8, blk_eval, knows_n TN d4 d5 (by rw [d7, show W.pc t j = 1213 from hpc]; decide), d3, Nat.mod_eq_of_lt (by omega)]
  have g4 : ((List.finRange 32).filterMap fun k => (ins k).map (·.arg)).sum = sumTo N 32 := by
    rw [show (fun k => (ins k).map (·.arg)) = fun q : Fin 32 => some (blk (nOf N q.val)) from funext g3, show (fun q : Fin 32 => some (blk (nOf N q.val))) = some ∘ fun q : Fin 32 => blk (nOf N q.val) from rfl, List.filterMap_eq_map,
      show (fun q : Fin 32 => blk (nOf N q.val)) = (fun q => blk (nOf N q)) ∘ Fin.val from rfl, ← List.map_map, show (List.finRange 32).map Fin.val = List.range 32 by decide, sum_list _ (sumTo N) rfl fun _ => rfl]
  unfold reduxOf
  rw [fold_is _ _ (by rw [g4]; omega), g4, Nat.zero_add]
end World

/-! ## The claims -/

def hT (e : Nat) : Term := .binary (.and 32) (.binary (.shl 32) (.binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1)) (.lit e)) (.lit (2 ^ e))
def limE (e : Nat) : Term := .binary (.shl 32) (.var 9804) (.lit e)
theorem hT_num : ∀ e < 4, 2 ≤ e → ∀ c < 148, (hT e).eval (fun _ => c) = 2 ^ e * (c / 2 % 2) := by decide +kernel
/-- What the text says of a claim by the tickets of shuffles `s1` and `s2`: the numbers `f`, `sl` and `bl` at head `q` are whether it failed, the slice and the block. -/
structure ClaimT (s1 s2 b1 b2 q f sl bl e : Nat) : Prop where
  pr : predT q = [b1, b2] ∧ (cutOf q).isSome ∧ q < len
  f1 : (f, some (.binary (.setp .ge 32 false) (.var (ans s1 0)) (limE e))) ∈ edge b1 q
  f2 : (f, some (.binary (.setp .ge 32 false) (.var (ans s2 0)) (limE e))) ∈ edge b2 q
  g1 : ∃ z, (sl, some (.ternary .selp (.binary (.add 32) (hT e) (.binary (.and 32) (.var (ans s1 0)) (.lit (2 ^ e - 1)))) z (.binary (.setp .lt 32 false) (.var (ans s1 0)) (limE e)))) ∈ edge b1 q ∧ z.avoids (ans b1 0) (ans b1 8) = true
  g2 : ∃ z, (sl, some (.ternary .selp z (.binary (.add 32) (.binary (.xor 32) (hT e) (.lit (2 ^ e))) (.binary (.and 32) (.var (ans s2 0)) (.lit (2 ^ e - 1)))) (.binary (.setp .ge 32 false) (.var (ans s2 0)) (limE e)))) ∈ edge b2 q ∧ z.avoids (ans b2 0) (ans b2 8) = true
  k1 : ∃ z, (bl, some (.ternary .selp (quoT (ans s1 0) e) z (.binary (.setp .lt 32 false) (.var (ans s1 0)) (limE e)))) ∈ edge b1 q ∧ z.avoids (ans b1 0) (ans b1 8) = true
  k2 : ∃ z, (bl, some (.ternary .selp z (quoT (ans s2 0) e) (.binary (.setp .ge 32 false) (.var (ans s2 0)) (limE e)))) ∈ edge b2 q ∧ z.avoids (ans b2 0) (ans b2 8) = true
  hd : headOf b1 ≤ s1 ∧ s1 < b1 ∧ headOf b2 ≤ s2 ∧ s2 < b2 ∧ b1 < len ∧ b2 < len ∧ 1214 ≤ b1 ∧ 1214 ≤ b2
  no : (List.range (b1 + 1 - s1)).all (fun j => !Nat.beq (s1 + j) 1270) = true ∧ (List.range (b2 + 1 - s2)).all (fun j => !Nat.beq (s2 + j) 1270) = true
  inb : within [(1214, 1367), (2580, 2700)] b1 = true ∧ within [(1214, 1367), (2580, 2700)] b2 = true
  sz : 2 ≤ e ∧ e ≤ 3 ∧ wd s1 = 2 ^ e ∧ wd s2 = 2 ^ e ∧ oth s1 = 0 ∧ oth s2 = 1
theorem claim1 : ClaimT 1289 1310 1298 1316 1317 120482 120480 120481 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨.lit 0, by decide +kernel, by decide⟩, ⟨.ternary .selp (.binary (.add 32) (hT 3) (.binary (.and 32) (.var 10412) (.lit 7))) (.lit 0) (.binary (.setp .lt 32 false) (.var 10412) (limE 3)), by decide +kernel, by decide +kernel⟩, ⟨.lit 0, by decide +kernel, by decide⟩,
    ⟨.ternary .selp (quoT 10412 3) (.lit 0) (.binary (.setp .lt 32 false) (.var 10412) (limE 3)), by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩
theorem claim2 : ClaimT 2592 2613 2601 2619 2620 137888 137889 137890 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨.var 137120, by decide +kernel, by decide⟩, ⟨.ternary .selp (.binary (.add 32) (hT 2) (.binary (.and 32) (.var 20836) (.lit 3))) (.var 137120) (.binary (.setp .lt 32 false) (.var 20836) (limE 2)), by decide +kernel, by decide +kernel⟩, ⟨.var 137121, by decide +kernel, by decide⟩,
    ⟨.ternary .selp (quoT 20836 2) (.var 137121) (.binary (.setp .lt 32 false) (.var 20836) (limE 2)), by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem low_bits {e x : Nat} (h2 : 2 ≤ e) (h3 : e ≤ 3) : (x &&& (2 ^ e - 1)) % 2 ^ 32 = x % 2 ^ e := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have : x % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
  have h4 : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) h3
  rw [Nat.mod_eq_of_lt (by omega)]
theorem other_half : ∀ e < 4, 2 ≤ e → ∀ c < 2, (2 ^ e * c ^^^ 2 ^ e) % 2 ^ 32 = 2 ^ e * ((c + 1) % 2) := by decide +kernel

theorem claim_nums {e a B : Nat} (hB : B ≤ 88) (h2 : 2 ≤ e) (h3 : e ≤ 3) : B * 2 ^ e % 2 ^ 32 % 2 ^ 32 = 2 ^ e * B ∧ 2 ^ e * 1 + a % 2 ^ e < 2 ^ 32 := by
  interval_cases e <;> omega

namespace World
variable {N : Nat → Nat}
/-- Thread `t` came through shuffle `s` at record `g`, in the round of its record `n`, and heard ticket `T` there. -/
def Got (W : World k d C) (t : Thread k) (g s T n : Nat) : Prop := g < n ∧ W.pc t g = s ∧ cnt (W.st t) 1270 g = cnt (W.st t) 1270 n ∧ W.ρ t (g + 1) (ans s 0) = T

theorem got_back {t : Thread k} {j b s : Nat} (hj : j < (W.runs t).length) (hpc : W.pc t j = b) (h1 : headOf b ≤ s) (h2 : s < b) (h3 : b < len) (h4 : (List.range (b + 1 - s)).all (fun j => !Nat.beq (s + j) 1270) = true) :
    W.Got t (j - (b - s)) s (W.ρ t j (ans s 0)) (j + 1) := by
  have T := W.way t
  obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := s) hj.le hpc h3 h1 h2
  have g5 := T.still' (q := s + 1) hj.le hpc h3 (by omega) (by omega) (t := .var (ans s 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  refine ⟨by omega, g2, ?_, ?_⟩
  · refine (cnt_same (by omega) fun m h5 h6 => ?_).symm
    have := (T.stretch hj.le hpc h3).2 (j - m) (by omega)
    rw [show j - (j - m) = m by omega] at this
    rw [this]
    have h7 := List.all_eq_true.1 h4 (b - (j - m) - s) (List.mem_range.2 (by omega))
    simp only [Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h7
    rwa [show s + (b - (j - m) - s) = b - (j - m) by omega] at h7
  · rw [show j - (b - (s + 1)) = j - (b - s) + 1 by omega] at g5
    exact g5.symm

theorem half_num {t : Thread k} {i e : Nat} (hi : i ≤ (W.runs t).length) (h2 : 2 ≤ e) (h3 : e ≤ 3) : (hT e).eval (W.ρ t i) = 2 ^ e * (t.1.val / 2 % 2) := by
  refine Eq.trans ?_ (hT_num e (by omega) h2 t.1.val (W.set.cta t))
  simp only [hT, Term.eval, cta_num hi]

/-- **What a claim comes to**: with ticket `T` below the tasks' number its block and slice; else it failed. -/
theorem claimed_by (TN : Lanes W N) {s1 s2 b1 b2 q f sl bl e : Nat} (X : ClaimT s1 s2 b1 b2 q f sl bl e) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = q)
    (h32 : ∀ s g, s = s1 ∨ s = s2 → g < (W.runs t).length → W.Past t (g + 1) → W.pc t g = s → W.ρ t (g + 1) (ans s 0) < 2 ^ 32) :
    ∃ s g T, (s = s1 ∧ W.pc t j = b1 ∧ g + (b1 - s1) = j ∨ s = s2 ∧ W.pc t j = b2 ∧ g + (b2 - s2) = j) ∧ W.Got t g s T (j + 1) ∧ (T < wd s * sumTo N 32 ∧ W.ρ t (j + 1) f = 0 ∧ W.ρ t (j + 1) bl = T / wd s ∧ W.ρ t (j + 1) sl = slice s t.1 T ∨ wd s * sumTo N 32 ≤ T ∧ W.ρ t (j + 1) f = 1) := by
  obtain ⟨⟨p1, p2, p3⟩, f1, f2, ⟨y1, g1, g1'⟩, ⟨y2, g2, g2'⟩, ⟨z1, k1, k1'⟩, ⟨z2, k2, k2'⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, ⟨n1, n2⟩, ⟨i1, i2⟩, ⟨e2, e3, w1, w2, o1, o2⟩⟩ := X
  have hpr := came_from W hj hq p3 p2
  have hB := sum_blk TN.small
  have hpj := hp.mono (Nat.le_succ j)
  have hp2 : 0 < 2 ^ e := Nat.two_pow_pos e
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have av : ∀ {s b : Nat}, s < b → 1214 ≤ b → (Term.var (ans s 0)).avoids (ans b 0) (ans b 8) = true ∧ (Term.var 9804).avoids (ans b 0) (ans b 8) = true ∧ (Term.var 3).avoids (ans b 0) (ans b 8) = true := fun {s b} h1 h2 => by
    simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega
  rcases hpr with h | h
  · have hG := got_back hj h d1 d2 d5 n1
    have hT := h32 s1 _ (.inl rfl) (hG.1.trans_le hj) (hp.mono hG.1) hG.2.1
    rw [hG.2.2.2] at hT
    obtain ⟨a1, a2, a3⟩ := av d2 d7
    simp only [Term.avoids] at a1 a2 a3
    have hs := sum_is TN hj.le hpj (by rw [h]; exact d5) (by rw [h]; exact i1)
    have e1 := edge_far W hj h hq rfl f1 (by simp only [Term.avoids, limE, a1, a2, Bool.and_true])
    have e4 := edge_far W hj h hq rfl g1 (by simp only [Term.avoids, limE, _root_.Lachesis.MegaMoe.hT, a1, a2, a3, g1', Bool.and_true])
    have e5 := edge_far W hj h hq rfl k1 (by simp only [Term.avoids, limE, quoT, a1, a2, k1', Bool.and_true])
    refine ⟨s1, _, _, .inl ⟨rfl, h, Nat.sub_add_cancel ((W.way t).at_ (q := s1) hj.le h d5 d1 d2).1⟩, hG, ?_⟩
    simp only [quoT, limE, Term.eval, op_shl _ _ _ (show e ≤ 32 by omega) (show e < 2 ^ 32 by omega), op_shr _ _ _ (show e ≤ 32 by omega) (show e < 2 ^ 32 by omega), op_ge, op_lt, op_sel, op_add, op_and, hs, half_num hj.le e2 e3, low_bits e2 e3] at e1 e4 e5
    rw [(claim_nums (a := 0) hB e2 e3).1, Nat.mod_eq_of_lt hT] at e1 e4 e5
    rw [w1]
    generalize W.ρ t j (ans s1 0) = T at *
    by_cases hc : T < 2 ^ e * sumTo N 32
    · refine .inl ⟨hc, ?_, ?_, ?_⟩
      · rw [e1, ite_eq_right (Nat.not_le_of_lt hc)]
      · rw [e5, ite_eq_left hc, ite_eq_right (by decide)]
      · rw [e4, ite_eq_left hc, ite_eq_right (by decide), slice, w1, o1, Nat.add_zero]
        have := (claim_nums (a := T) hB e2 e3).2
        have h6 : 2 ^ e * (t.1.val / 2 % 2) ≤ 2 ^ e * 1 := Nat.mul_le_mul_left _ (by omega)
        exact Nat.mod_eq_of_lt (by omega)
    · exact .inr ⟨Nat.le_of_not_lt hc, by rw [e1, ite_eq_left (Nat.le_of_not_lt hc)]⟩
  · have hG := got_back hj h d3 d4 d6 n2
    have hT := h32 s2 _ (.inr rfl) (hG.1.trans_le hj) (hp.mono hG.1) hG.2.1
    rw [hG.2.2.2] at hT
    obtain ⟨a1, a2, a3⟩ := av d4 d8
    simp only [Term.avoids] at a1 a2 a3
    have hs := sum_is TN hj.le hpj (by rw [h]; exact d6) (by rw [h]; exact i2)
    have e1 := edge_far W hj h hq rfl f2 (by simp only [Term.avoids, limE, a1, a2, Bool.and_true])
    have e4 := edge_far W hj h hq rfl g2 (by simp only [Term.avoids, limE, _root_.Lachesis.MegaMoe.hT, a1, a2, a3, g2', Bool.and_true])
    have e5 := edge_far W hj h hq rfl k2 (by simp only [Term.avoids, limE, quoT, a1, a2, k2', Bool.and_true])
    refine ⟨s2, _, _, .inr ⟨rfl, h, Nat.sub_add_cancel ((W.way t).at_ (q := s2) hj.le h d6 d3 d4).1⟩, hG, ?_⟩
    simp only [quoT, limE, Term.eval, op_shl _ _ _ (show e ≤ 32 by omega) (show e < 2 ^ 32 by omega), op_shr _ _ _ (show e ≤ 32 by omega) (show e < 2 ^ 32 by omega), op_ge, op_sel, op_add, op_and, op_xor, hs, half_num hj.le e2 e3, low_bits e2 e3, other_half e (by omega) e2 _ (Nat.mod_lt (t.1.val / 2) (by decide : 0 < 2))] at e1 e4 e5
    rw [(claim_nums (a := 0) hB e2 e3).1, Nat.mod_eq_of_lt hT] at e1 e4 e5
    rw [w2]
    generalize W.ρ t j (ans s2 0) = T at *
    by_cases hc : T < 2 ^ e * sumTo N 32
    · refine .inl ⟨hc, ?_, ?_, ?_⟩
      · rw [e1, ite_eq_right (Nat.not_le_of_lt hc)]
      · rw [e5, ite_eq_right (Nat.not_le_of_lt hc), ite_eq_left rfl]
      · rw [e4, ite_eq_right (Nat.not_le_of_lt hc), ite_eq_left rfl, slice, w2, o2, Nat.mod_add_mod]
        have := (claim_nums (a := T) hB e2 e3).2
        have h6 : 2 ^ e * ((t.1.val / 2 + 1) % 2) ≤ 2 ^ e * 1 := Nat.mul_le_mul_left _ (by omega)
        exact Nat.mod_eq_of_lt (by omega)
    · exact .inr ⟨Nat.le_of_not_lt hc, by rw [e1, ite_eq_left (Nat.le_of_not_lt hc)]⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.claimed_by
