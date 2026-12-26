import Kernels.MegaMoe.NumJ
import Kernels.MegaMoe.Made
import Kernels.MegaMoe.LackS5

/-! # In a run that ends the epilogue's lanes come to each line of a round whose rows the task has -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

/-- From `A` one stays in `R` till one comes to `K`, but for the ways `X`; and `Z` is not in `R`. -/
def ontoOk (A K Z : Nat) (R X : List (Nat × Nat)) : Bool := within R A && !within R Z && R.all fun (a, b) => Nat.ble b len && (List.range (b - a)).all fun j =>
  (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all fun q => within R q || Nat.beq q K || X.any fun e => Nat.beq e.1 (a + j) && Nat.beq e.2 q

theorem onto {A K Z : Nat} {R X : List (Nat × Nat)} (ok : ontoOk A K Z R X = true) (hA : W.pc t i = A) (hj : j < (W.runs t).length) (hZ : W.pc t j = Z) (hij : i ≤ j) (hX : ∀ m, i ≤ m → m < j → ∀ e ∈ X, W.pc t m = e.1 → W.pc t (m + 1) ≠ e.2) :
    ∃ m, i < m ∧ m ≤ j ∧ W.pc t m = K ∧ ∀ x, i ≤ x → x < m → within R (W.pc t x) = true := by
  unfold ontoOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have T := W.way t
  have key : ∀ n, (∃ m, i < m ∧ m ≤ j ∧ W.pc t m = K ∧ ∀ x, i ≤ x → x < m → within R (W.pc t x) = true) ∨ (i + n ≤ j → ∀ x, i ≤ x → x ≤ i + n → within R (W.pc t x) = true) := by
    intro n
    induction n with
    | zero => right; intro _ x a b; rw [show x = i by omega, hA]; exact h1
    | succ n ih =>
      rcases ih with h | h
      · exact .inl h
      by_cases hn : i + (n + 1) ≤ j
      swap
      · exact .inr fun h => absurd h hn
      have hall := h (by omega)
      have hr := hall (i + n) (by omega) le_rfl
      have hil : i + n < (W.runs t).length := by omega
      obtain ⟨⟨a, b⟩, e1, e2⟩ := List.any_eq_true.1 hr
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at e2
      have h4 := List.all_eq_true.1 h3 _ e1
      dsimp only at h4
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
      have h5 := List.all_eq_true.1 h4.2 (W.pc t (i + n) - a) (List.mem_range.2 (by omega))
      rw [show a + (W.pc t (i + n) - a) = W.pc t (i + n) by omega] at h5
      have hs : W.pc t (i + n + 1) ∈ Warp.succs (W.pc t (i + n)) (line (W.pc t (i + n))).1 (line (W.pc t (i + n))).2 := by
        rcases T.goes hil with h6 | ⟨h6, -⟩
        · exfalso
          have := T.pc_lt (i := i + n + 1) (by omega)
          rw [h6] at this; exact Nat.lt_irrefl _ this
        · exact h6
      have h7 := List.all_eq_true.1 h5 _ hs
      simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true] at h7
      rcases h7 with (h7 | h7) | ⟨e, h7, h8, h9⟩
      · right; intro _ x a b
        rcases Nat.lt_or_eq_of_le b with b | rfl
        · exact hall x a (by omega)
        · exact h7
      · left; exact ⟨i + n + 1, by omega, by omega, h7, fun x a b => hall x a (by omega)⟩
      · exact absurd h9.symm (hX (i + n) (by omega) (by omega) e h7 h8.symm)
  rcases key (j - i) with h | h
  · exact h
  · have := h (by omega) j hij (by omega)
    rw [hZ, h2] at this; cases this

/-! ## The entries of the rounds -/

def entry : Nat → Nat := fun rr => [2985, 3627, 4262].getD rr 0
theorem rounds_ok : ontoOk 2985 3626 4922 [(2985, 3626)] [] = true ∧ ontoOk 3627 4261 4922 [(3627, 4261)] [] = true ∧ domOk 2979 [(2980, 4923)] = true ∧ ontoOk 2985 3616 4922 [(2985, 3583), (3613, 3616)] [(3582, 3583)] = true ∧ ontoOk 3627 4250 4922 [(3627, 4218), (4247, 4250)] [(4217, 4218)] = true ∧
    ontoOk 4262 4889 4922 [(4262, 4857), (4886, 4889)] [(4856, 4857)] = true ∧ ontoOk 2985 3590 4922 [(2985, 3590)] [(3582, 3613), (3584, 3625), (3589, 3625)] = true ∧ ontoOk 3627 4223 4922 [(3627, 4223)] [(4217, 4247), (4219, 4260), (4221, 4260)] = true ∧
    ontoOk 4262 4862 4922 [(4262, 4862)] [(4856, 4886), (4858, 4899), (4860, 4899)] = true := by decide +kernel

/-- **A lane of the half comes to a round that has rows**, and from there to the task's end. -/
theorem enters_round (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {c n b s r rr : Nat} (hj : Job W c n 1 b s) (hw : 8 ≤ wp v) (hv : ld v.1 = ld c) (h5 : Posted W c n 5 r) (hrr : rr < 3) (hr : 120 * ((wp v - 8) / 4) + 40 * rr < r) :
    ∃ m0 m1, m0 < m1 ∧ m1 < (W.runs v).length ∧ W.Past v (m1 + 1) ∧ W.pc v m0 = entry rr ∧ W.pc v m1 = 4922 ∧ World.rnd W v m0 = n + 1 ∧ ∀ x, m0 ≤ x → x ≤ m1 → W.pc v x ≠ 2918 := by
  have T := W.way v
  obtain ⟨r1, r2, a1, a2, a3, -, a5, a6, a7, a8, -⟩ := gone_through hx hc hj (by decide) (v := v) ⟨by omega, by omega⟩ hv
  rw [epi_lp hw] at a5 a7
  rw [epi_count hw] at a6 a8
  obtain ⟨m, b1, b2, b3⟩ := epi_end hw a2 a3 a7 a8 hv.symm hj
  have hml : m < (W.runs v).length := by omega
  obtain ⟨o1, o2, o3, -⟩ := rounds_ok
  obtain ⟨j, c1, c2, c3⟩ := T.since_dom o3 hml.le (by change within _ (W.pc v m) = true; rw [b2]; decide) (T.pc_lt hml)
  have c2 : W.pc v j = 2979 := c2
  have no : ∀ x, j ≤ x → x ≤ m → W.pc v x ≠ 2918 := fun x x1 x2 => by
    rcases Nat.eq_or_lt_of_le x1 with rfl | x1
    · rw [c2]; decide
    · have := c3 x x1 x2
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change 2980 ≤ W.pc v x ∧ _ at this; omega
  have hcnt : ∀ x, j ≤ x → x ≤ m → cnt (W.st v) 2918 x = n + 1 := fun x x1 x2 => by
    rw [← b3]; exact (cnt_same x2 fun y y1 y2 => no y (by omega) (by omega)).symm
  have hp : W.Past v (m + 1) := a3.mono (by omega)
  -- a test tells
  have tells : ∀ {p c a H E : Nat} {bb : Bool}, (p, c, a, bb, H, E) ∈ testL → ∀ {x}, j ≤ x → x ≤ m → W.pc v x = p → 120 * ((wp v - 8) / 4) + c < r → W.pc v (x + 1) = H := fun {p c a H E bb} h1 {x} x1 x2 h2 h3 => by
    obtain ⟨n', r', d1, d2, d3⟩ := test_says TN h1 (show x < (W.runs v).length by omega) (hp.mono (by omega)) hw h2
    rw [rnd_is hw, hcnt x x1 x2] at d1
    obtain rfl : n' = n := by omega
    obtain rfl := post_pair d2 h5 hv
    exact d3.2 h3
  have e0 := tells (show (2979, 0, 0, true, 2985, 4899) ∈ testL by decide) le_rfl c1.le c2 (by omega)
  have ne : ∀ {x}, x ≤ m → W.pc v x ≠ 4922 → x + 1 ≤ m := fun {x} h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact h
    · exact absurd b2 h2
  have f0 : j + 1 ≤ m := c1
  have fin : ∀ {x rr}, j ≤ x → x ≤ m → W.pc v x = entry rr → entry rr ≠ 4922 → ∃ m0 m1, m0 < m1 ∧ m1 < (W.runs v).length ∧ W.Past v (m1 + 1) ∧ W.pc v m0 = entry rr ∧ W.pc v m1 = 4922 ∧ World.rnd W v m0 = n + 1 ∧ ∀ x, m0 ≤ x → x ≤ m1 → W.pc v x ≠ 2918 := fun {x rr} x1 x2 x3 x4 =>
    ⟨x, m, ne x2 (by rw [x3]; exact x4), hml, hp, x3, b2, by rw [rnd_is hw, hcnt x x1 x2], fun y y1 y2 => no y (by omega) y2⟩
  rcases (by omega : rr = 0 ∨ 1 ≤ rr) with rfl | h1
  · exact fin (x := j + 1) (rr := 0) (by omega) f0 e0 (by decide)
  obtain ⟨m', g1, g2, g3, -⟩ := onto o1 e0 hml b2 f0 (fun _ _ _ _ h => by cases h)
  have e1 := tells (show (3626, 40, 2, false, 3627, 4899) ∈ testL by decide) (by omega) g2 g3 (by omega)
  have f1 := ne g2 (by rw [g3]; decide)
  rcases (by omega : rr = 1 ∨ rr = 2) with rfl | rfl
  · exact fin (x := m' + 1) (rr := 1) (by omega) f1 e1 (by decide)
  obtain ⟨m'', q1, q2, q3, -⟩ := onto o2 e1 hml b2 f1 (fun _ _ _ _ h => by cases h)
  have e2 := tells (show (4261, 80, 4, false, 4262, 4899) ∈ testL by decide) (by omega) q2 q3 (by omega)
  exact fin (x := m'' + 1) (rr := 2) (by omega) (ne q2 (by rw [q3]; decide)) e2 (by decide)

/-! ## Ways that a warp does not take -/

/-- A term of the warp and the lane alone. -/
def seatT : Flow.Term → Bool | .lit _ => true | .var v => Nat.beq v 284 || Nat.beq v 2 | .unary _ x | .part x _ _ | .disp x _ _ => seatT x | .binary _ x y => seatT x && seatT y | .ternary _ x y z => seatT x && seatT y && seatT z
def seatV (w l v : Nat) : Nat := bif Nat.beq v 284 then w else bif Nat.beq v 2 then l else 0
theorem seat_eval {ρ : Valuation} {w l : Nat} (hw : ρ 284 = w) (hl : ρ 2 = l) : ∀ x : Flow.Term, seatT x = true → x.eval ρ = x.eval (seatV w l)
  | .lit _, _ => rfl
  | .var v, h => by
    simp only [seatT, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | rfl
    · exact hw
    · exact hl
  | .unary _ x, h | .part x _ _, h | .disp x _ _, h => by simp only [Flow.Term.eval, seat_eval hw hl x h]
  | .binary _ x y, h => by
    simp only [seatT, Bool.and_eq_true] at h
    simp only [Flow.Term.eval, seat_eval hw hl x h.1, seat_eval hw hl y h.2]
  | .ternary _ x y z, h => by
    simp only [seatT, Bool.and_eq_true] at h
    simp only [Flow.Term.eval, seat_eval hw hl x h.1.1, seat_eval hw hl y h.1.2, seat_eval hw hl z h.2]
/-- Lane `l` of warp `w` does not go from `p` to `q`. -/
def shutE (p q w l : Nat) : Bool := match line p with
  | (some (r, true), .bra z) => !Nat.beq z (p + 1) && Nat.ble 24 p && match look (bankAt p) r with | some c => seatT c && (if q = z then Nat.beq (c.eval (seatV w l)) 0 else Nat.beq q (p + 1) && !Nat.beq (c.eval (seatV w l)) 0) | none => false
  | _ => false
theorem not_there {p q : Nat} (h : shutE p q (wp t) (ln t) = true) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : W.pc t (i + 1) ≠ q := by
  intro hq
  unfold shutE at h
  split at h
  swap
  · cases h
  rename_i r z hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨hz, h24⟩, h⟩ := h
  have hz : z ≠ p + 1 := fun h => by rw [h, Nat.beq_refl] at hz; cases hz
  split at h
  swap
  · cases h
  rename_i c hc
  rw [Bool.and_eq_true] at h
  have e := seat_eval (ρ := W.ρ t i) (w := wp t) (l := ln t) ((fit hi.le hp (by omega)).1.base 284 rfl) (ln_num hi.le) c h.1
  have hb := took_br hi hpc hl hc
  rw [e] at hb
  have h2 := h.2
  split at h2
  · rename_i hqz
    rw [Nat.beq_eq] at h2
    exact hb.1 (by rw [hq, hqz]; exact hz) h2
  · rename_i hqz
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
    have := hb.2 (by rw [hq]; exact hqz)
    rw [this] at h2; exact absurd h2.2 (by decide)
theorem shuts_ok : ((List.range 32).all fun l => [8, 12].all (fun w => shutE 3582 3583 w l && shutE 4217 4218 w l && shutE 4856 4857 w l) && [9, 13].all fun w => [(3582, 3613), (3584, 3625), (3589, 3625), (4217, 4247), (4219, 4260), (4221, 4260), (4856, 4886), (4858, 4899), (4860, 4899)].all fun e => shutE e.1 e.2 w l) = true := by decide +kernel

/-! ## The lane that copies -/

def electOf (rr : Nat) : Nat := [3616, 4250, 4889].getD rr 0
def copyOf (rr : Nat) : Nat := [3622, 4257, 4896].getD rr 0
theorem elects_ok : ((List.range 3).all fun rr => let K := electOf rr; let p := copyOf rr
    soleOk K p && straightOk K p && Nat.blt (K + 1) p && Nat.blt p 4922 && Nat.beq (turnOf p) rr && rowCp.any (Nat.beq p)) = true := by decide +kernel

/-- **In a round that has rows one lane of the half's first warp copies them out.** -/
theorem copier (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {c n b s r rr : Nat} (hj : Job W c n 1 b s) (hw : wp v = 8 ∨ wp v = 12) (hv : ld v.1 = ld c) (h5 : Posted W c n 5 r) (hrr : rr < 3) (hr : 120 * ((wp v - 8) / 4) + 40 * rr < r) :
    ∃ u i, Mate v u ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = copyOf rr ∧ World.rnd W u i = n + 1 := by
  have ok := List.all_eq_true.1 elects_ok rr (List.mem_range.2 hrr)
  dsimp only at ok
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o7⟩, o8⟩, -⟩, -⟩ := ok
  -- every lane of the warp comes to the election
  have votes : ∀ u, Mate v u → ∃ j m, j < m ∧ m < (W.runs u).length ∧ W.Past u (m + 1) ∧ W.pc u j = electOf rr ∧ W.pc u m = 4922 ∧ cnt (W.st u) 2918 j = n + 1 ∧ ∀ x, j ≤ x → x ≤ m → W.pc u x ≠ 2918 := fun u hm => by
    have hwu : wp u = 8 ∨ wp u = 12 := by rw [← hm.2]; exact hw
    have hw8 : 8 ≤ wp u := by omega
    obtain ⟨m0, m1, a1, a2, a3, a4, a5, a6, a7⟩ := enters_round TN hx hc hj hw8 (by rw [← hm.1]; exact hv) h5 hrr (by rw [← hm.2]; exact hr)
    have sh := List.all_eq_true.1 shuts_ok (ln u) (List.mem_range.2 (ln_lt u))
    rw [Bool.and_eq_true] at sh
    have sh := List.all_eq_true.1 sh.1 (wp u) (by rcases hwu with h | h <;> rw [h] <;> decide)
    simp only [Bool.and_eq_true] at sh
    obtain ⟨-, -, -, k1, k2, k3, -⟩ := rounds_ok
    have go : ∀ {A K : Nat} {R : List (Nat × Nat)} {p q : Nat}, ontoOk A K 4922 R [(p, q)] = true → shutE p q (wp u) (ln u) = true → W.pc u m0 = A → ∃ m, m0 < m ∧ m ≤ m1 ∧ W.pc u m = K := fun {A K R p q} h1 h2 h3 => by
      obtain ⟨m, g1, g2, g3, -⟩ := onto h1 h3 a2 a5 a1.le fun x x1 x2 e he h4 => by
        obtain rfl := List.mem_singleton.1 he
        exact not_there h2 (by omega) (a3.mono (by omega)) h4
      exact ⟨m, g1, g2, g3⟩
    obtain ⟨m, g1, g2, g3⟩ : ∃ m, m0 < m ∧ m ≤ m1 ∧ W.pc u m = electOf rr := by
      rcases (by omega : rr = 0 ∨ rr = 1 ∨ rr = 2) with rfl | rfl | rfl
      · exact go k1 sh.1.1 a4
      · exact go k2 sh.1.2 a4
      · exact go k3 sh.2 a4
    refine ⟨m, m1, lt_of_le_of_ne g2 fun h => ?_, a2, a3, g3, a5, ?_, fun x x1 x2 => a7 x (by omega) x2⟩
    · rw [h, a5] at g3; omega
    · rw [rnd_is hw8] at a6
      rw [cnt_same g1.le fun x x1 x2 => a7 x x1 (by omega), a6]
  obtain ⟨u, u1, u2, u3⟩ := W.thread v.1.val (wp v) (led k d v) (W.set.cta v) (W.wp_lt v) (W.led_lt v)
  have hm : Mate v u := ⟨Fin.ext u1.symm, u2.symm⟩
  obtain ⟨j, m, e1, d1, d2, e2, d3, e4, d5⟩ := votes u hm
  have hjl : j < (W.runs u).length := by omega
  obtain ⟨x, c', -, m', -, hK, -, hne, -⟩ := sole_lines o1
  have h10 := (elect_led hK hne hjl (d2.mono (by omega)) e2).trans ((W.led_mate hm).symm.trans u3.symm)
  have go := goes_on o1 o2 d1 (by rw [d3]; omega) e2 (by omega) (W.clean (d2.mono (by omega))) h10 o7
  obtain ⟨f1, f2⟩ := go (copyOf rr - electOf rr) le_rfl
  have f2 : W.pc u (j + (copyOf rr - electOf rr)) = copyOf rr := by rw [f2]; omega
  have hlt : j + (copyOf rr - electOf rr) < m := lt_of_le_of_ne f1 fun h => by rw [h, d3] at f2; omega
  refine ⟨u, _, hm, by omega, d2.mono (by omega), f2, ?_⟩
  rw [rnd_is (by omega), cnt_same (by omega : j ≤ j + (copyOf rr - electOf rr)) fun x x1 x2 => d5 x x1 (by omega), e4]
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.enters_round
#print axioms Lachesis.MegaMoe.Num.copier
