import Kernels.MegaMoe.Jobs4

/-! # A round's end: a task, or the last letter -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def shufL : List Nat := [1289, 1310, 2592, 2613]
/-- From the shuffle the thread goes on to its claim's end, so many lines on, at head 1317 or 2620. -/
def gap (s : Nat) : Nat := if s = 1310 ∨ s = 2613 then 6 else 9
def endOf (s : Nat) : Nat := if s ≤ 1310 then 1317 else 2620
/-- The numbers with which the scheduler comes to 2678: the slice, the block, the kind, whether it is the end, the expert, the block of the expert's, the rows. -/
theorem edges_out : predT 2678 = [1366, 2629, 2677] ∧
    ((138400, some (Term.var 120480)) ∈ edge 1366 2678 ∧ (138401, some (Term.var 120481)) ∈ edge 1366 2678 ∧ (138404, some (Term.lit 1)) ∈ edge 1366 2678 ∧ (138405, some (Term.lit 0)) ∈ edge 1366 2678 ∧ (138407, some (Term.var 120736)) ∈ edge 1366 2678 ∧ (138408, some (Term.var 120737)) ∈ edge 1366 2678 ∧ (138409, some (Term.var 120738)) ∈ edge 1366 2678 ∧ (138403, some (Term.lit 4096)) ∈ edge 1366 2678 ∧ (138402, some (Term.lit 2048)) ∈ edge 1366 2678) ∧
    ((138404, some (Term.lit 0)) ∈ edge 2629 2678 ∧ (138405, some (Term.lit 1)) ∈ edge 2629 2678) ∧
    ((138400, some (Term.var 21521)) ∈ edge 2677 2678 ∧ (138401, some (Term.var 21522)) ∈ edge 2677 2678 ∧ (138404, some (Term.var 21519)) ∈ edge 2677 2678 ∧ (138405, some (Term.var 21520)) ∈ edge 2677 2678 ∧ (138407, some (Term.var 138144)) ∈ edge 2677 2678 ∧ (138408, some (Term.var 138145)) ∈ edge 2677 2678 ∧ (138409, some (Term.var 138146)) ∈ edge 2677 2678 ∧ (138403, some (Term.var 21518)) ∈ edge 2677 2678 ∧ (138402, some (Term.var 21523)) ∈ edge 2677 2678) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem dsts2677 : (Instr.dsts (line 2677).2)[3]? = some 1041 ∧ (Instr.dsts (line 2677).2)[4]? = some 1042 ∧ (Instr.dsts (line 2677).2)[5]? = some 960 ∧ (Instr.dsts (line 2677).2)[6]? = some 961 ∧ (Instr.dsts (line 2677).2)[2]? = some 1040 ∧ (Instr.dsts (line 2677).2)[7]? = some 1039 := by decide +kernel
theorem heads_out : headOf 1366 = 1360 ∧ headOf 1350 = 1317 ∧ headOf 1359 = 1317 ∧ headOf 2629 = 2620 ∧ headOf 2677 = 2671 ∧ headOf 2661 = 2620 ∧ headOf 2670 = 2620 ∧ headOf 2619 = 2613 ∧ headOf 2610 = 2591 ∧ headOf 2612 = 2591 ∧ headOf 2689 = 2678 ∧ headOf 2711 = 2700 := by decide +kernel
theorem line2601 : line 2601 = (some (2001, true), .bra 2620) ∧ look (bankAt 2601) 2001 = some (.binary (.or 1) (.binary (.setp .lt 32 false) (.var 20836) (limE 2)) (.binary (.setp .lt 32 false) (.binary (.shl 32) (.var 9804) (.lit 3)) (.lit 148))) ∧ predT 2613 = [2610, 2612] := by decide +kernel
theorem or_no {a b : Prop} [Decidable a] [Decidable b] (h : ((if a then 1 else 0) ||| (if b then 1 else 0)) % 2 ^ 1 = 0) : ¬a := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

namespace World
variable {N : Nat → Nat}

theorem Got.mono {t : Thread k} {g s T n n' : Nat} (h : W.Got t g s T n) (h1 : n ≤ n') (h2 : cnt (W.st t) 1270 n = cnt (W.st t) 1270 n') : W.Got t g s T n' :=
  ⟨h.1.trans_le h1, h.2.1, h.2.2.1.trans h2, h.2.2.2⟩

/-- Where the thread came to its block of lines. -/
theorem arrived (W : World k d C) {t : Thread k} {i p q : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q ≤ p) (h0 : 0 < q) (h3 : (List.range (p - q)).all (fun j => !Nat.beq (q + j) 1270) = true) :
    ∃ m, m + 1 ≤ i ∧ m < (W.runs t).length ∧ W.Past t (m + 1) ∧ W.pc t (m + 1) = q ∧ cnt (W.st t) 1270 (m + 1) = cnt (W.st t) 1270 i ∧ ∀ v, 100000 ≤ v ∨ v < ans q 0 → W.ρ t i v = W.ρ t (m + 1) v := by
  obtain ⟨a1, a2, a3, a4⟩ := to_head W hi hpc hl h1 h2 h3
  obtain ⟨m, hm⟩ : ∃ m, i - (p - q) = m + 1 := by
    cases h : i - (p - q) with
    | zero => rw [h] at a2; have := (W.way t).pc0.symm.trans a2; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at a2 a3 a4
  exact ⟨m, by omega, by omega, hp.mono (by omega), a2, a3, a4⟩

theorem ticket_low {t : Thread k} {s g : Nat} (hs : s ∈ shufL) (hg : g < (W.runs t).length) (hp : W.Past t (g + 1)) (hpc : W.pc t g = s) : W.ρ t (g + 1) (ans s 0) < 2 ^ 32 := by
  have : ∃ K p v b, (K, p, s, v, b) ∈ draws := by
    simp only [shufL, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [⟨_, _, _, _, .head _⟩, ⟨_, _, _, _, .tail _ (.head _)⟩, ⟨_, _, _, _, .tail _ (.tail _ (.head _))⟩, ⟨_, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩]
  obtain ⟨K, p, v, b, hx⟩ := this
  obtain ⟨_, _, _, x, -, -, -, -, h, -⟩ := heard_draw hx hg hp hpc
  rw [h]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem cnt_step {t : Thread k} {j p : Nat} (h : W.pc t j = p) (hp : p ≠ 1270) : cnt (W.st t) 1270 j = cnt (W.st t) 1270 (j + 1) :=
  (cnt_same (Nat.le_succ j) fun m h1 h2 => by obtain rfl : m = j := by omega
                                              rw [show (W.st t m).pc = p from h]; exact hp).symm

/-- What a thread has come to at 2678: a task by ticket `T` of shuffle `s`, or, its own queue's ticket of the second matrix past the tasks, the end. -/
def Won (W : World k d C) (N : Nat → Nat) (t : Thread k) (n s g T : Nat) : Prop := s ∈ shufL ∧ W.Got t g s T n ∧ T < wd s * sumTo N 32 ∧ W.ρ t n 138404 = kd s ∧ W.ρ t n 138405 = 0 ∧ W.ρ t n 138401 = T / wd s ∧ W.ρ t n 138400 = slice s t.1 T ∧
  Cut N (W.ρ t n 138401) (W.ρ t n 138407) (W.ρ t n 138408) (W.ρ t n 138409) ∧ W.ρ t n 138403 = 4096 / kd s ∧ W.ρ t n 138402 = 2048
/-- Where that was found out. -/
def Seen (W : World k d C) (t : Thread k) (n A q f x : Nat) : Prop := A < n ∧ W.pc t A = q ∧ cnt (W.st t) 1270 A = cnt (W.st t) 1270 n ∧ W.ρ t A f = x
def Lost (W : World k d C) (N : Nat → Nat) (t : Thread k) (n : Nat) : Prop := W.ρ t n 138404 = 0 ∧ W.ρ t n 138405 = 1 ∧ ∃ g T, W.Got t g 2592 T n ∧ 4 * sumTo N 32 ≤ T

theorem out (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 2678) :
    (∃ s g T, W.Won N t (j + 1) s g T ∧ (s ≤ 1310 ∧ W.pc t j = 1366 ∨ 1310 < s ∧ W.pc t j = 2677 ∧ W.ρ t j 137890 = T / wd s) ∧ g + gap s + 1 < j + 1 ∧ W.pc t (g + gap s) = s + gap s ∧ W.pc t (g + gap s + 1) = endOf s ∧ cnt (W.st t) 1270 (g + gap s + 1) = cnt (W.st t) 1270 (j + 1)) ∨
      W.Lost N t (j + 1) ∧ (W.pc t j = 2629 ∧ ∃ A, W.Seen t (j + 1) A 2620 137888 1) := by
  obtain ⟨pr, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩⟩ := edges_out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := heads_out
  have hpj := hp.mono (Nat.le_succ j)
  have T := W.way t
  have low : ∀ s1 s2, s1 ∈ shufL → s2 ∈ shufL → ∀ s g, s = s1 ∨ s = s2 → g < (W.runs t).length → W.Past t (g + 1) → W.pc t g = s → W.ρ t (g + 1) (ans s 0) < 2 ^ 32 := fun s1 s2 m1 m2 s g hs hg hpg hpc =>
    ticket_low (by rcases hs with rfl | rfl <;> assumption) hg hpg hpc
  have hpr := came_from W hj hq (by decide) (by decide +kernel)
  rw [pr] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h
  · left
    obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := arrived W hj.le hpj h (by decide) h1 (by decide) (by decide) (by decide)
    have hpr := came_from W m2 m4 (by decide) (by decide +kernel)
    rw [edges1360.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    obtain ⟨p, p1, p2, p3⟩ : ∃ p, W.pc t m = p ∧ headOf p = 1317 ∧ p < len ∧ 1318 < p ∧ (List.range (p - 1317)).all (fun j => !Nat.beq (1317 + j) 1270) = true := by
      rcases hpr with h | h
      · exact ⟨_, h, h2, by decide, by decide, by decide⟩
      · exact ⟨_, h, h3, by decide, by decide, by decide⟩
    obtain ⟨p3, p4, p5⟩ := p3
    obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := arrived W m2.le (m3.mono (Nat.le_succ m)) p1 p3 p2 (by omega) (by decide) p5
    obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges1360
    have h0 : W.ρ t m 120482 = 0 := T.passed1 (q := 1318) (r := 973) (u := 2580) (c := .var 120482) m2.le p1 p3 (by omega) (by omega) q1 q2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at p3; omega)
    have k1 : ∀ v, v = 120480 ∨ v = 120481 ∨ v = 120482 → W.ρ t (m + 1) v = W.ρ t (n + 1) v := fun v hv => by
      rw [← n6 v (.inl (by omega))]
      by_contra hc
      have : W.pc t (m + 1) = 1317 := by rcases hv with rfl | rfl | rfl <;> exact head_change W m2 (by decide) (by decide +kernel) hc
      omega
    obtain ⟨s, g, T0, hs, hG, hh⟩ := claimed_by TN claim1 n2 n3 n4 (low _ _ (by simp [shufL]) (by simp [shufL]))
    have hc' : cnt (W.st t) 1270 (n + 1) = cnt (W.st t) 1270 (j + 1) := by rw [n5, cnt_step p1 (by omega), m5, cnt_step h (by decide)]
    have hG' : W.Got t g s T0 (j + 1) := hG.mono (by omega) hc'
    rcases hh with ⟨w1, w2, w3, w4⟩ | ⟨-, w2⟩
    · have hB := sum_blk TN.small
      have hbl : W.ρ t (m + 1) 120481 < sumTo N 32 := by
        rw [k1 _ (by omega), w3]
        exact Nat.div_lt_of_lt_mul w1
      have hc := cut_at TN pickT1 m2 m3 m4 hbl
      have hs' : s ∈ shufL ∧ s ≤ 1310 ∧ g + gap s = n ∧ W.pc t n = s + gap s := by rcases hs with ⟨rfl, x1, x2⟩ | ⟨rfl, x1, x2⟩ <;> exact ⟨by simp [shufL], by decide, x2, x1⟩
      refine ⟨s, g, T0, ⟨hs'.1, hG', w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inl ⟨hs'.2.1, h⟩, by omega, by rw [hs'.2.2.1]; exact hs'.2.2.2, by rw [hs'.2.2.1, endOf, ite_eq_left hs'.2.1]; exact n4, by rw [hs'.2.2.1]; exact hc'⟩
      · rw [edge_far W hj h hq rfl a3 rfl, kd, ite_eq_left hs'.2.1]; rfl
      · exact edge_far W hj h hq rfl a4 rfl
      · rw [edge_far W hj h hq rfl a2 (by decide)]
        change W.ρ t j 120481 = _
        rw [m6 _ (.inl (by decide)), k1 _ (by omega), w3]
      · rw [edge_far W hj h hq rfl a1 (by decide)]
        change W.ρ t j 120480 = _
        rw [m6 _ (.inl (by decide)), k1 _ (by omega), w4]
      · rw [edge_far W hj h hq rfl a2 (by decide), edge_far W hj h hq rfl a5 (by decide), edge_far W hj h hq rfl a6 (by decide), edge_far W hj h hq rfl a7 (by decide)]
        change Cut N (W.ρ t j 120481) (W.ρ t j 120736) (W.ρ t j 120737) (W.ρ t j 120738)
        rw [m6 _ (.inl (by decide)), m6 _ (.inl (by decide)), m6 _ (.inl (by decide)), m6 _ (.inl (by decide))]
        exact hc
      · rw [edge_far W hj h hq rfl a8 rfl, kd, ite_eq_left hs'.2.1]; rfl
      · exact edge_far W hj h hq rfl a9 rfl
    · rw [n6 _ (.inl (by decide)), w2] at h0; cases h0
  · right
    obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := arrived W hj.le hpj h (by decide) h4 (by decide) (by decide) (by decide)
    obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges2671
    have h0 : W.ρ t j 137888 ≠ 0 := (took_br hj h q1 q2).1 (by rw [hq]; decide)
    obtain ⟨s, g, T0, hs, hG, hh⟩ := claimed_by TN claim2 n2 n3 n4 (low _ _ (by simp [shufL]) (by simp [shufL]))
    have hc' : cnt (W.st t) 1270 (n + 1) = cnt (W.st t) 1270 (j + 1) := by rw [n5, cnt_step h (by decide)]
    refine ⟨⟨edge_far W hj h hq rfl b1 rfl, edge_far W hj h hq rfl b2 rfl, ?_⟩, h, n + 1, by omega, n4, hc', ?_⟩
    swap
    · rcases hh with ⟨-, w2, -⟩ | ⟨-, w2⟩
      · rw [n6 _ (.inl (by decide)), w2] at h0; exact absurd rfl h0
      · exact w2
    have hG' : W.Got t g s T0 (j + 1) := hG.mono (by omega) hc'
    rcases hs with ⟨rfl, h11, -⟩ | ⟨rfl, h11, -⟩
    · rcases hh with ⟨-, w2, -⟩ | ⟨w1, -⟩
      · rw [n6 _ (.inl (by decide)), w2] at h0; exact absurd rfl h0
      · exact ⟨g, T0, hG', w1⟩
    · obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := arrived W n2.le (n3.mono (Nat.le_succ n)) h11 (by decide) h8 (by decide) (by decide) (by decide)
      have hpr := came_from W m2 m4 (by decide) (by decide +kernel)
      obtain ⟨l1, l2, l3⟩ := line2601
      rw [l3] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ : ∃ p, W.pc t m = p ∧ headOf p ≤ 2592 ∧ p < len ∧ 2601 < p ∧ (List.range (p + 1 - 2592)).all (fun j => !Nat.beq (2592 + j) 1270) = true ∧ within [(1214, 1367), (2580, 2700)] p = true := by
        rcases hpr with h | h
        · exact ⟨_, h, by rw [h9]; decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨_, h, by rw [h10]; decide, by decide, by decide, by decide, by decide⟩
      have hG2 := got_back m2 p1 p2 (by omega) p3 p5
      have h12 := T.passed1 (q := 2601) m2.le p1 p3 (by omega) (by omega) l1 l2 (by simp only [Term.avoids, limE, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at p3; omega)
      have hs := sum_is TN m2.le (m3.mono (Nat.le_succ m)) (by rw [p1]; exact p3) (by rw [p1]; exact p6)
      have hT := ticket_low (s := 2592) (by simp [shufL]) (hG2.1.trans_le m2) (m3.mono hG2.1) hG2.2.1
      rw [hG2.2.2.2] at hT
      simp only [limE, Term.eval, op_or, op_lt] at h12
      have h13 := or_no h12
      change ¬W.ρ t m (ans 2592 0) % 2 ^ 32 < _ at h13
      rw [hs, op_shl _ _ _ (by decide) (by decide), (claim_nums (e := 2) (a := 0) (sum_blk TN.small) (by decide) (by decide)).1, Nat.mod_eq_of_lt hT] at h13
      exact ⟨_, _, hG2.mono (by omega) (by rw [m5, cnt_step h11 (by decide), n5, cnt_step h (by decide)]), Nat.le_of_not_lt h13⟩
  · left
    obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := arrived W hj.le hpj h (by decide) h5 (by decide) (by decide) (by decide)
    have hpr := came_from W m2 m4 (by decide) (by decide +kernel)
    rw [edges2671.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    obtain ⟨p, p1, p2, p3⟩ : ∃ p, W.pc t m = p ∧ headOf p = 2620 ∧ p < len ∧ 2629 < p ∧ (List.range (p - 2620)).all (fun j => !Nat.beq (2620 + j) 1270) = true := by
      rcases hpr with h | h
      · exact ⟨_, h, h6, by decide, by decide, by decide⟩
      · exact ⟨_, h, h7, by decide, by decide, by decide⟩
    obtain ⟨p3, p4, p5⟩ := p3
    obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := arrived W m2.le (m3.mono (Nat.le_succ m)) p1 p3 p2 (by omega) (by decide) p5
    obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges2671
    have h0 : W.ρ t m 137888 = 0 := T.passed1 (q := 2629) (r := 1994) (u := 2678) (c := .var 137888) m2.le p1 p3 (by omega) (by omega) q1 q2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at p3; omega)
    have k1 : ∀ v, v = 137888 ∨ v = 137889 ∨ v = 137890 → W.ρ t (m + 1) v = W.ρ t (n + 1) v := fun v hv => by
      rw [← n6 v (.inl (by omega))]
      by_contra hc
      have : W.pc t (m + 1) = 2620 := by rcases hv with rfl | rfl | rfl <;> exact head_change W m2 (by decide) (by decide +kernel) hc
      omega
    obtain ⟨s, g, T0, hs, hG, hh⟩ := claimed_by TN claim2 n2 n3 n4 (low _ _ (by simp [shufL]) (by simp [shufL]))
    have hc' : cnt (W.st t) 1270 (n + 1) = cnt (W.st t) 1270 (j + 1) := by rw [n5, cnt_step p1 (by omega), m5, cnt_step h (by decide)]
    have hG' : W.Got t g s T0 (j + 1) := hG.mono (by omega) hc'
    rcases hh with ⟨w1, w2, w3, w4⟩ | ⟨-, w2⟩
    · have hbl : W.ρ t (m + 1) 137890 < sumTo N 32 := by
        rw [k1 _ (by omega), w3]
        exact Nat.div_lt_of_lt_mul w1
      have hc := cut_at TN pickT2 m2 m3 m4 hbl
      have hs' : s ∈ shufL ∧ 1310 < s ∧ g + gap s = n ∧ W.pc t n = s + gap s := by rcases hs with ⟨rfl, x1, x2⟩ | ⟨rfl, x1, x2⟩ <;> exact ⟨by simp [shufL], by decide, x2, x1⟩
      have hr := spin_regs hj hpj (W.clean hpj) h
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := dsts2677
      have ev : ∀ {v i x y}, (v, some (Term.var (ans 2677 i))) ∈ edge 2677 2678 → i < 8 → (Instr.dsts (line 2677).2)[i]? = some x → (W.st t (j + 1)).regs x = some y → W.ρ t (j + 1) v = y := fun {v i x y} e1 e2 e3 e4 => by
        rw [T.enters' hj h hq rfl e1]
        simp only [Term.eval, bump]
        rw [ite_eq_left (by unfold ans; omega), show ans 2677 i - ans 2677 0 = i by unfold ans; omega, e3]
        change ((W.st t (j + 1)).regs x).getD 0 = y
        rw [e4]; rfl
      refine ⟨s, g, T0, ⟨hs'.1, hG', w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inr ⟨hs'.2.1, h, ?_⟩, by omega, by rw [hs'.2.2.1]; exact hs'.2.2.2, by rw [hs'.2.2.1, endOf, ite_eq_right (by omega)]; exact n4, by rw [hs'.2.2.1]; exact hc'⟩
      · rw [ev (i := 3) c3 (by decide) o1 (hr (1041, 2) (by simp)), kd, ite_eq_right (by omega)]
      · exact ev (i := 4) c4 (by decide) o2 (hr (1042, 0) (by simp))
      · rw [ev (i := 6) c2 (by decide) o4 (hr (961, W.ρ t j 137890) (by simp)), m6 _ (.inl (by decide)), k1 _ (by omega), w3]
      · rw [ev (i := 5) c1 (by decide) o3 (hr (960, W.ρ t j 137889) (by simp)), m6 _ (.inl (by decide)), k1 _ (by omega), w4]
      · rw [ev (i := 6) c2 (by decide) o4 (hr (961, W.ρ t j 137890) (by simp)), edge_far W hj h hq rfl c5 (by decide), edge_far W hj h hq rfl c6 (by decide), edge_far W hj h hq rfl c7 (by decide)]
        change Cut N (W.ρ t j 137890) (W.ρ t j 138144) (W.ρ t j 138145) (W.ρ t j 138146)
        rw [m6 _ (.inl (by decide)), m6 _ (.inl (by decide)), m6 _ (.inl (by decide)), m6 _ (.inl (by decide))]
        exact hc
      · rw [ev (i := 2) c8 (by decide) o5 (hr (1040, 2048) (by simp)), kd, ite_eq_right (by omega)]
      · exact ev (i := 7) c9 (by decide) o6 (hr (1039, 2048) (by simp))
      · rw [m6 _ (.inl (by decide)), k1 _ (by omega), w3]
    · rw [n6 _ (.inl (by decide)), w2] at h0; cases h0
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.out
