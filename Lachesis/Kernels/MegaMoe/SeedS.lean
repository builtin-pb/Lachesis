import Kernels.MegaMoe.SeedW

/-! # The scales of the pool's rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j p x iu : Nat} {a : W.E}

/-- The lines by which a lane hears a row's number, and loads one of its scales' words and stores it. -/
theorem scale_said : (line 468 = (none, .shfl .idx 350 351 (.reg 286) (.reg 272) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 468) (.reg 286) = some (.var 105127) ∧ rd (bankAt 468) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) ∧ headOf 488 ≤ 468) ∧
    (line 738 = (none, .shfl .idx 557 558 (.reg 286) (.reg 272) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 738) (.reg 286) = some (.var 110243) ∧ rd (bankAt 738) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) ∧ headOf 756 ≤ 738) := by decide +kernel
theorem scale_loads : (line 488 = (none, .ld .weak (.sp .global) 4 [371] (.disp 370 64 191000832)) ∧ ((rd (bankAt 488) (.disp 370 64 191000832)).any fun t => sameT (strip t) (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 3844) (.lit 64))) (.binary (.mulWide 32 false) (.var 2) (.lit 4))) 64 191000832)) = true) ∧
    (line 756 = (none, .ld .weak (.sp .global) 4 [576] (.disp 575 64 191000832)) ∧ ((rd (bankAt 756) (.disp 575 64 191000832)).any fun t => sameT (strip t) (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.and 64) (.unary (.cvt 64 32 false) (.binary (.shl 32) (.var 2) (.lit 2))) (.lit 60))) (.binary (.mulWide 32 false) (.var 6004) (.lit 64))) 64 191000832)) = true) := by decide +kernel
theorem scale_stores : (line 496 = (none, .st .weak (.sp .global) 4 (.disp 378 64 235567872) [.reg 371]) ∧ rd (bankAt 496) (.reg 371) = some (.var 4004) ∧ headOf 496 ≤ 488) ∧ (line 763 = (none, .st .weak (.sp .global) 4 (.disp 582 64 235567872) [.reg 576]) ∧ rd (bankAt 763) (.reg 576) = some (.var 6148) ∧ headOf 763 ≤ 756) := by decide +kernel
theorem scale_num1 {B x l : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 17280) (hl : l < 32) : (((B + x % 2 ^ 32 * (64 % 2 ^ 32)) % 2 ^ 64 + l % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 191000832) % 2 ^ 64 = B + (191000832 + 4 * (16 * x + l)) := by omega
theorem and_60 : ∀ l < 32, ((l * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 &&& 60) % 2 ^ 64 = 4 * (l % 16) := by decide
theorem scale_num2 {B x l : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 17280) (hl : l < 16) : (((B + 4 * l) % 2 ^ 64 + x % 2 ^ 32 * (64 % 2 ^ 32)) % 2 ^ 64 + 191000832) % 2 ^ 64 = B + (191000832 + 4 * (16 * x + l)) := by omega

namespace World
/-- **The row whose scale a lane loads**, told by lane 0 or 1 of the warp in the same turn. -/
theorem told_row {p s v x : Nat} (hs : (p, s, v, x) ∈ [(488, 468, 105127, 351), (756, 738, 110243, 558)]) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ W.ρ t i (ans s 0) = W.ρ u j v := by
  have TN := told_all_right W
  have T := W.way t
  obtain ⟨⟨l1, r1, q1, h1⟩, l2, r2, q2, h2⟩ := scale_said
  have small : ∀ {u : Thread k} {j v : Nat}, j < (W.runs u).length → W.Past u j → (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ owed → W.ρ u j v ≤ 17279 := fun {u j v} hj hp h => by
    obtain ⟨z, e, -, g, -⟩ := (wide facts_ok ranges_ok owed_ok hj.le hp (owed_all TN u j hj.le hp)).1 _ (List.mem_append_right _ h)
    have e : W.ρ u j v = 0 + z := e
    have g : z ≤ 17279 := g
    omega
  have key : ∀ {x0 : Nat}, line s = (none, .shfl .idx x0 x (.reg 286) (.reg 272) (.imm 31) (.imm 4294967295)) → x0 ≠ x → rd (bankAt s) (.reg 286) = some (.var v) → rd (bankAt s) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) → headOf p ≤ s → s < p → p < len → ¬(s ≤ 846 ∧ 846 < p) → (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ owed → ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ W.ρ t i (ans s 0) = W.ρ u j v := fun {x0} hl hx hr hq hh hsp hpl h8 hlow => by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh hsp
    have m0 := (T.at_ (q := s) hi.le hpc hpl hh hsp).1
    have hln : W.ρ t (i - (p - s)) 2 = ln t := ln_num m1.le
    have h32 := ln_lt t
    have hq' : (Term.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)).eval (W.ρ t (i - (p - s))) = ln t / 16 := by
      simp only [Term.eval, op_mov, hln, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]; omega
    obtain ⟨n, ⟨u, j, c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact hl) hx (by rw [m3]; exact hr) (by rw [m3]; exact hq) (by rw [hq']; omega)
    have hm : Mate u t := ⟨c1, c2⟩
    have ms : (line s).2.mask.isSome := by rw [hl]; rfl
    have hT := (at_meet hm c4 m1 c5 (hp.mono m2.le) (by rw [c7, m3]; exact ms) (by rw [m3]; exact ms) c6).2
    have e2 : trn W t (i - (p - s)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m g1 g2 hq => by
      obtain ⟨-, g3, -⟩ := T.at_ (q := s + (m - (i - (p - s)))) hi.le hpc hpl (by omega) (by omega)
      rw [show i - (p - (s + (m - (i - (p - s))))) = m by omega, hq] at g3
      exact h8 ⟨by omega, by omega⟩
    refine ⟨u, j, hm, c3.trans hq', c4, c5, c7.trans m3, (hT.cnt 846 (by decide +kernel)).trans e2, ?_⟩
    rw [m4 0 (by decide), hl]
    change ((W.st t (i - (p - s) + 1)).regs x0).getD 0 = _
    have := small c4 c5 hlow
    rw [g5, Option.getD_some, c8, Term.eval, Nat.mod_eq_of_lt (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact key l1 (by decide) r1 q1 h1 (by decide) (by decide) (by decide) (by simp [owed])
  · exact key l2 (by decide) r2 q2 h2 (by decide) (by decide) (by decide) (by simp [owed])

/-- **A lane's row is one number for the whole of a turn.** -/
theorem row_same (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hn : trn W t i = trn W t j) :
    (424 ≤ W.pc t i ∧ W.pc t i < 575 ∧ 424 ≤ W.pc t j ∧ W.pc t j < 575 → W.ρ t i 105127 = W.ρ t j 105127) ∧ (686 ≤ W.pc t i ∧ W.pc t i < 847 ∧ 686 ≤ W.pc t j ∧ W.pc t j < 847 → W.ρ t i 110243 = W.ρ t j 110243) := by
  have T := W.way t
  have start : ∀ {H E x : Nat}, domOk H [(H + 1, E)] = true → x < (W.runs t).length → H ≤ W.pc t x → W.pc t x < E → E ≤ 847 → H ≠ 846 → ∃ a ≤ x, W.pc t a = H ∧ trn W t a = trn W t x ∧ ∀ m, a < m → m ≤ x → H < W.pc t m ∧ W.pc t m < E := fun {H E x} hd hx h1 h2 h3 h4 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · obtain ⟨a, a1, a2, a3, a4⟩ := dom_visit hd hx.le h1 h2 h3 h4
      exact ⟨a, a1.le, a2, a3, a4⟩
    · exact ⟨x, le_rfl, h1.symm, rfl, fun m m1 m2 => by omega⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, a1, a2, a3, a4⟩ := start singleDom hi h1 h2 (by decide) (by decide)
    obtain ⟨b, b1, b2, b3, b4⟩ := start singleDom hj h3 h4 (by decide) (by decide)
    have z : ∀ {x}, x < (W.runs t).length → W.pc t x = 424 → cnt (W.st t) 424 x = 0 := fun {x} h1 h2 => by
      have := T.pot s424 (i := x) h1.le (a := 0) (T.pc_lt h1) (by rw [show (W.st t x).pc = 424 from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    obtain rfl := T.visit_eq a2 b2 ((z (by omega) a2).trans (z (by omega) b2).symm)
    exact (T.same (H := 395) (by decide +kernel) (by decide) a1 hi.le fun m m1 m2 hm => by
      have := a4 m m1 m2; have hm : W.pc t m = 395 := hm; omega).trans (T.same (H := 395) (by decide +kernel) (by decide) b1 hj.le fun m m1 m2 hm => by
      have := b4 m m1 m2; have hm : W.pc t m = 395 := hm; omega).symm
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, a1, a2, a3, a4⟩ := start pairDom hi h1 h2 (by decide) (by decide)
    obtain ⟨b, b1, b2, b3, b4⟩ := start pairDom hj h3 h4 (by decide) (by decide)
    have z : ∀ {x}, x < (W.runs t).length → W.pc t x = 686 → (cnt (W.st t) 686 x : Int) = trn W t x := fun {x} h1 h2 => by
      have := T.pot p686 (i := x) h1.le (a := 0) (T.pc_lt h1) (by rw [show (W.st t x).pc = 686 from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    obtain rfl := T.visit_eq a2 b2 (by have := z (by omega) a2; have := z (by omega) b2; omega)
    exact (T.same (H := 678) (by decide +kernel) (by decide) a1 hi.le fun m m1 m2 hm => by
      have := a4 m m1 m2; have hm : W.pc t m = 678 := hm; omega).trans (T.same (H := 678) (by decide +kernel) (by decide) b1 hj.le fun m m1 m2 hm => by
      have := b4 m m1 m2; have hm : W.pc t m = 678 := hm; omega).symm

theorem _root_.Lachesis.MegaMoe.scale_way : (domOk 470 [(471, 575)] = true ∧ flatOn 471 25 = true ∧ line 470 = (some (347, true), .bra 497) ∧ look (bankAt 470) 347 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15))) ∧
    (domOk 740 [(741, 847)] = true ∧ flatOn 741 22 = true ∧ line 740 = (some (554, true), .bra 764) ∧ look (bankAt 740) 554 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 31))) := by decide +kernel

/-- **The store of each word of the scales of the row that an add counts**, by the lane of the warp whose word it is. -/
theorem scale_stored (hd : W.AddOf p u iu a) (A : W.At p x) {c : Nat} (hc : c < 16) : ∃ (w : W.E) (t : Thread k) (m n : Nat), n < 2 ^ 32 ∧ W.H.ev w = .own t (t, m) 0 (.acc ⟨gl k (bufA k + 235567872 + 4 * (168960 * c + 256 * (p / 240) + scr (p % 240))) 4, .write .weak n⟩) ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (191000832 + 4 * (16 * x + c) + b)) := by
  have TN := told_all_right W
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨-, hx, hlow⟩ := A.low
  have hrow := hd.row A
  obtain ⟨d1, d2, y0, d3⟩ := id hd
  have hiu := ev_lt d3
  have hpu := past_of d3
  obtain ⟨_, _, AA⟩ := add_at TN.toLanes hiu hpu d1
  have hl1 := AA.l
  obtain ⟨t, t1, t2, t3⟩ := W.thread u.1.val (wp u) (16 * ln u + c) (W.set.cta u) (W.wp_lt u) (by omega)
  have hm : Mate t u := ⟨Fin.ext t1, t2⟩
  have T := W.way t
  -- the lane has come to the turn's last meeting
  obtain ⟨J, hJ, hpJ, hJpc, hJn, -⟩ := end_heard hm d3 (add_plain d3 d1) le_rfl (by omega)
  have go : ∀ {B q r z E : Nat} {cb : Term}, domOk B [(B + 1, E)] = true → flatOn (B + 1) q = true → line B = (some (r, true), .bra z) → look (bankAt B) r = some cb → (∀ j ≤ (W.runs t).length, cb.eval (W.ρ t j) = 0) → B + 1 + q < W.pc t J → W.pc t J < E → E ≤ 847 → B ≠ 846 →
      ∃ i < J, W.pc t i = B + 1 + q ∧ trn W t i = trn W u iu := fun {B q r z E cb} e1 e2 e3 e4 e5 e6 e7 e8 e9 => by
    obtain ⟨j, j1, j2, j3, j4⟩ := dom_visit e1 hJ.le (by omega) e7 e8 e9
    have g1 : W.pc t (j + 1) = B + 1 := by
      by_contra h
      exact (took_br (by omega) j2 e3 e4).1 h (e5 _ (by omega))
    obtain ⟨g2, g3⟩ := ahead (t := t) hJ.le e2 g1 j1 fun n hn => by omega
    have g4 : j + 1 + q < J := by
      rcases Nat.lt_or_eq_of_le g2 with h | h
      · exact h
      · rw [h] at g3; omega
    have h1 := cnt_up (st := W.st t) (K := 846) (show j ≤ j + 1 + q by omega)
    have h2 := cnt_up (st := W.st t) (K := 846) g4.le
    exact ⟨_, g4, g3, by unfold trn at *; omega⟩
  obtain ⟨⟨w1, w2, w3, w4⟩, w5, w6, w7, w8⟩ := scale_way
  have hln : ∀ j ≤ (W.runs t).length, W.ρ t j 2 = ln t := fun j h => ln_num h
  obtain ⟨i, hi, hpc, hn⟩ : ∃ i < J, (W.pc t i = 496 ∧ W.pc u iu = 573 ∨ W.pc t i = 763 ∧ W.pc u iu = 845) ∧ trn W t i = trn W u iu := by
    rcases d1 with h | h
    · have hJ' : W.pc t J = 556 := by rw [hJpc, h]; rfl
      obtain ⟨i, i1, i2, i3⟩ := go w1 w2 w3 w4 (fun j hj => by simp only [Term.eval, op_gt, op_mov, hln j hj, t3, AA.z h]; exact ite_eq_right (by omega)) (by omega) (by omega) (by decide) (by decide)
      exact ⟨i, i1, .inl ⟨i2, h⟩, i3⟩
    · have hJ' : W.pc t J = 828 := by rw [hJpc, h]; rfl
      obtain ⟨i, i1, i2, i3⟩ := go w5 w6 w7 w8 (fun j hj => by simp only [Term.eval, op_gt, op_mov, hln j hj, t3]; exact ite_eq_right (by omega)) (by omega) (by omega) (by decide) (by decide)
      exact ⟨i, i1, .inr ⟨i2, h⟩, i3⟩
  have hil : i < (W.runs t).length := by omega
  have hpi : W.Past t i := hpJ.mono hi.le
  -- its place
  obtain ⟨u1, j1, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := scale_put hil hpi (hpc.imp (·.1) (·.1))
  obtain rfl : u1 = u := Mate.eq (f1.trans hm) (by rw [f2, t3]; omega)
  have hplc : plc W u1 j1 = p := by
    obtain ⟨g1, g2⟩ := adds_tell TN.toLanes hiu hpu d1
    rw [← d2, g2]
    refine plc_same f3 hiu ?_ (f6.trans hn)
    unfold TellsAt at f5
    rcases hpc with ⟨h, h'⟩ | ⟨h, h'⟩
    · have := f8.1 h; omega
    · have : ¬W.pc u1 j1 < 575 := fun h3 => by have := f8.2 h3; omega
      omega
  rw [hplc, show ln t % 16 = c by omega] at f9
  -- what it loaded
  have h32 := ln_lt t
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := scale_loads
  obtain ⟨⟨r1, r2, r3⟩, r4, r5, r6⟩ := scale_stores
  have loaded : ∀ {P L s v x0 r g ao : Nat} {X : Term}, W.pc t i = P → headOf P ≤ L → L < P → P < len → (L, s, v, x0) ∈ [(488, 468, 105127, 351), (756, 738, 110243, 558)] → line L = (none, .ld .weak (.sp .global) 4 [r] (.disp ao 64 191000832)) → ((rd (bankAt L) (.disp ao 64 191000832)).any fun t => sameT (strip t) X) = true → rd (bankAt P) (.reg r) = some (.var g) → g = ans L 0 → 118 ≤ L →
      (∀ j < i, W.ρ t j (ans s 0) = x → W.ρ t j 1036 = bufA k → W.ρ t j 2 = ln t → X.eval (W.ρ t j) = bufA k + (191000832 + 4 * (16 * x + c))) → (∀ (j : Nat), j < (W.runs u1).length → W.pc u1 j = s → trn W u1 j = trn W u1 iu → W.ρ u1 j v = x) → ¬(L ≤ 846 ∧ 846 < P) →
      ∃ n < 2 ^ 32, (W.st t i).val (env k d t) (.reg r) = some n ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (191000832 + 4 * (16 * x + c) + b)) := fun {P L s v x0 r g ao X} q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 => by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hil q1 q2 q3
    have hsame : trn W t (i - (P - L)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m g1 g2 hq => by
      have m0 := (T.at_ (q := L) hil.le q1 q4 q2 q3).1
      obtain ⟨-, g3, -⟩ := T.at_ (q := L + (m - (i - (P - L)))) hil.le q1 q4 (by omega) (by omega)
      rw [show i - (P - (L + (m - (i - (P - L))))) = m by omega, hq] at g3
      exact q13 ⟨by omega, by omega⟩
    obtain ⟨u2, j2, e1, e2, e3, e4, e5, e6, e7⟩ := told_row q5 m1 (hpi.mono m2.le) m3
    obtain rfl : u2 = u1 := Mate.eq (e1.trans hm) (by rw [e2, t3]; omega)
    have hv := e7.trans (q12 j2 e3 e5 (e6.trans (hsame.trans hn)))
    have Nm := W.nx (List.getElem?_eq_getElem m1)
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 q7
    have hadr : (W.st t (i - (P - L))).val (env k d t) (.disp ao 64 191000832) = some (bufA k + (191000832 + 4 * (16 * x + c))) := by
      rw [rd_ok Nm.win Nm.lt32 Nm.on.2 (by rw [show (W.st t (i - (P - L))).pc = L from m3]; exact h1), ← strip_eval, sameT_eq h2]
      exact congrArg some (q11 _ m2 hv (buf m1.le (hpi.mono m2.le) (by omega) Nm.lt) (hln _ m1.le))
    obtain ⟨n, n1, n2, n3⟩ := host_word m1 (hpi.mono m2) ((congrArg line m3).trans q6) hadr (by omega) (by omega) (by omega)
    refine ⟨n, n1, ?_, n3⟩
    have Ni := W.nx (List.getElem?_eq_getElem hil)
    rw [rd_ok Ni.win Ni.lt32 Ni.on.2 (a := .reg r) (by rw [show (W.st t i).pc = P from q1]; exact q8), Term.eval, q9, m4 0 (by decide), q6]
    change some (((W.st t (i - (P - L) + 1)).regs r).getD 0) = _
    rw [n2, Option.getD_some]
  obtain ⟨r, aw, n, hline, hn32, hval, hbits⟩ : ∃ r aw n, line (W.pc t i) = (none, .st .weak (.sp .global) 4 (.disp aw 64 235567872) [.reg r]) ∧ n < 2 ^ 32 ∧ (W.st t i).val (env k d t) (.reg r) = some n ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (191000832 + 4 * (16 * x + c) + b)) := by
    rcases hpc with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left h'] at hrow
      have h0 := AA.z h'
      obtain ⟨n, e1, e2, e3⟩ := loaded h r3 (by decide) (by decide) (.head _) s1 s2 r2 rfl (by decide) (fun j hj h1 h2 h3 => by
        rw [show (191000832 : Int) = ((191000832 : Nat) : Int) from rfl, disp_eval]
        simp only [Term.eval, op_add, op_wide32, show W.ρ t j 3844 = x from h1, h2, h3]
        rw [show ln t = c by omega]; exact scale_num1 h64 hx (by omega)) (fun j hj h1 h2 => by rw [← hrow]; exact (row_same hj hiu h2).1 (by omega)) (by decide)
      exact ⟨_, _, n, (congrArg line h).trans r1, e1, e2, e3⟩
    · rw [ite_eq_right (by omega)] at hrow
      obtain ⟨n, e1, e2, e3⟩ := loaded h r6 (by decide) (by decide) (.tail _ (.head _)) s3 s4 r5 rfl (by decide) (fun j hj h1 h2 h3 => by
        rw [show (191000832 : Int) = ((191000832 : Nat) : Int) from rfl, disp_eval]
        simp only [Term.eval, op_add, op_wide32, op_and, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), show W.ρ t j 6004 = x from h1, h2, h3]
        rw [and_60 _ h32, show ln t % 16 = c by omega]; exact scale_num2 h64 hx hc) (fun j hj h1 h2 => by rw [← hrow]; exact (row_same hj hiu h2).2 (by omega)) (by decide)
      exact ⟨_, _, n, (congrArg line h).trans r4, e1, e2, e3⟩
  have hs := scr_lt (show p % 240 < 240 from Nat.mod_lt _ (by decide))
  have hadr := (f9 (.disp aw 64 235567872, 4) (by rw [hline]; exact .head _)).2
  have hrec := (W.nx (List.getElem?_eq_getElem hil)).rec_st1 (show line (W.st t i).pc = _ from hline) hadr (W.set.glBytes t hB (by omega) (by omega) (by decide) (by omega)) hval
  obtain ⟨w, hw⟩ := hpJ i hi ((own_of (List.getElem?_eq_getElem hil)).2 (by rw [hrec]; rfl) : ownAt W.runs t i 0 0 = some _)
  rw [Nat.mod_eq_of_lt (show n < 2 ^ (8 * 4) by omega)] at hw
  exact ⟨w, t, i, n, hn32, hw, hbits⟩
end World
end Lachesis.MegaMoe
