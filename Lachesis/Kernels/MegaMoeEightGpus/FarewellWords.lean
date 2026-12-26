import Kernels.MegaMoeEightGpus.FarewellSig

/-! # The ranks' other words: who reads the sums, clears them, and says that results are owed and there

Lanes of warps 0 to 3 of every block, and of the scheduler, wait at an expert's sum (491, 512, 2721, 2743); warp 0 of block `e + 1` clears expert `e`'s (858); block 0's warp 8 adds -1 to its own word for each rank (3273), and 1 to each rank's word for it (5799). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## The sums -/

/-- A wait at an expert's sum: its line, the first expert, its registers for the address, the number read, its upper_half half, and the test; the line of the branch past it, its register and its aim. -/
structure PollAt where
  p : Nat
  off : Nat
  a : Nat
  x : Nat
  y : Nat
  z : Nat
  q : Nat
  r : Nat
  to_ : Nat
def pollsT : List PollAt := [⟨491, 0, 354, 355, 356, 357, 487, 350, 493⟩, ⟨512, 32, 375, 376, 377, 378, 508, 371, 514⟩, ⟨2721, 0, 2088, 2089, 2090, 2091, 2717, 2084, 2723⟩, ⟨2743, 32, 2110, 2111, 2112, 2113, 2739, 2106, 2745⟩]
def laneT (off : Nat) : Term := if off = 0 then .unary .mov (.var 2) else .binary (.add 32) (.unary .mov (.var 2)) (.lit off)
def sumPollT (off : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (laneT off) (.lit 8))) (.lit 33536)) 64 0
abbrev pollBody (x y z : Nat) : LoopBody Nat := [(.and 64, y, [.reg x, .imm 18446744069414584320]), (.setp .ne 64 false, z, [.reg y, .imm 34359738368])]
theorem polls_lines : ∀ P ∈ pollsT, line P.p = (none, .spin (.strong .acquire .sys) (.sp .global) 8 P.x (.disp P.a 64 0) (pollBody P.x P.y P.z) P.z true) ∧ rd (bankAt P.p) (.disp P.a 64 0) = some (sumPollT P.off) ∧
    line P.q = (some (P.r, true), .bra P.to_) ∧ look (bankAt P.q) P.r = some (.binary (.setp .gt 32 false) (laneT P.off) (.lit 47)) := by
  intro P hP
  simp only [pollsT, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;> decide +kernel
theorem polls_small : ∀ P ∈ pollsT, (P.off = 0 ∨ P.off = 32) ∧ headOf P.p ≤ P.q ∧ P.q < P.p ∧ P.to_ ≠ P.q + 1 ∧ 118 ≤ P.p ∧ P.p < 6503 ∧ P.p < 3089 ∧ P.y ≠ P.x ∧ P.z ≠ P.x ∧ ((Term.binary (.setp .gt 32 false) (laneT P.off) (.lit 47)).avoids (ans P.q 0) (ans P.p 8)) = true := by decide +kernel
theorem lane_num {ρ : Valuation} {l off : Nat} (ho : off = 0 ∨ off = 32) (hl : ρ 2 = l) (h : l < 32) : (laneT off).eval ρ = off + l := by
  rcases ho with rfl | rfl
  · simp [laneT, Term.eval, op_mov, hl]
  · simp only [laneT, show ¬(32 : Nat) = 0 by decide, ite_false, Term.eval, op_add, op_mov, hl]; omega
theorem sum_addr {b m : Nat} (h : b + At.size ≤ 2 ^ 64) (hm : m < 64) : (((b + m % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 33536) % 2 ^ 64 + 0) % 2 ^ 64 = b + At.sum m := by unfold At.size At.sum at *; omega
theorem upper_half (z : Nat) (h : z < 2 ^ 64) : z &&& 18446744069414584320 = z / 2 ^ 32 * 2 ^ 32 := by
  rw [show (18446744069414584320 : Nat) = (2 ^ 32 - 1) <<< 32 by decide, show z / 2 ^ 32 * 2 ^ 32 = (z >>> 32) <<< 32 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 32 ≤ i
  · rw [show 32 + (i - 32) = i by omega]
    by_cases h32 : i - 32 < 32
    · simp [h4, h32]
    · simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (show 64 ≤ i by omega)))]
  · simp [h4]
theorem ends_poll {z : Nat} (h : z < 2 ^ 64) : (AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [z, 18446744069414584320], 34359738368] == 0) = decide (z / 2 ^ 32 = 8) := by
  rw [op_ne, op_and, upper_half z h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  have h1 : z / 2 ^ 32 * 2 ^ 32 % 2 ^ 64 % 2 ^ 64 = z / 2 ^ 32 * 2 ^ 32 := by omega
  rw [h1]
  by_cases h2 : z / 2 ^ 32 = 8
  · rw [h2]; decide
  · rw [ite_eq_left (by omega)]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

namespace World
/-- **A wait at an expert's sum.** -/
theorem at_poll {P : PollAt} (hP : P ∈ pollsT) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = P.p) : P.off + ln t < 48 ∧
    ∃ (c : Cond) (u0 u1 : Val) (pk : Nat), (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (At.sum (P.off + ln t)) 8, .read (.strong .acquire .sys) (.test c) u0⟩], [.acc ⟨bytesOf k k.r (At.sum (P.off + ln t)) 8, .read (.strong .acquire .sys) (.wait c) u1⟩]], []⟩ ∧
      (∃ b q, c = .exits b q true) ∧ (∀ z < 2 ^ 64, c.eval (.num z) = some (decide (z / 2 ^ 32 = 8))) ∧ (W.st t (i + 1)).regs P.x = some (u1.loaded 8 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨l1, l2, l3, l4⟩ := polls_lines P hP
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := polls_small P hP
  have hln := ln_lt t
  have en := lane_num (ρ := W.ρ t i) s1 (ln_num hi.le) hln
  have h48 : P.off + ln t < 48 := by
    have c := passed_br hi.le hpc (by unfold len; omega) s2 s3 l3 l4 s10 s4
    rw [show (Term.binary (.setp .gt 32 false) (laneT P.off) (.lit 47)).eval (W.ρ t i) = AluOp.apply (.setp .gt 32 false) [(laneT P.off).eval (W.ρ t i), 47] from rfl, en, op_gt] at c
    by_contra h0
    rw [ite_eq_left (by omega)] at c; cases c
  refine ⟨h48, ?_⟩
  have ha : (W.st t i).val (env k t) (.disp P.a 64 0) = some (C.buffer k.r k.r + At.sum (P.off + ln t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = P.p from hpc]; exact l2), sumPollT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    rw [show (Term.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (laneT P.off) (.lit 8))) (.lit 33536)).eval (W.ρ t i) = AluOp.apply (.add 64) [AluOp.apply (.add 64) [W.ρ t i 1036, AluOp.apply (.mulWide 32 false) [(laneT P.off).eval (W.ρ t i), 8]], 33536] from rfl,
      en, op_add, op_add, op_wide32, buf_at hi.le hp (by omega) (by unfold tlen; omega)]
    exact congrArg some (sum_addr (W.set.buf_low W.set.gpu).1 (by omega))
  have hs : At.sum (P.off + ln t) = 33536 + 8 * (P.off + ln t) := rfl
  have hb := W.set.bytes_buf t W.set.gpu (o := At.sum (P.off + ln t)) (w := 8) (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)
  have hl := (congrArg line hpc).trans l1
  have hv := spin_valid hi hp (by omega) hl W.set.gpu (by decide) (by decide) (by rw [hs]; unfold At.size; omega) (by rw [hs]; omega) ha
  have hS := iter_two (e := env k t) (s := W.st t i) (u := P.x) (y := P.y) (x := P.z) (m := 34359738368) (n := 18446744069414584320) (b := .imm 18446744069414584320) (o := .and 64) (c := .ne) (w := 64) (sg := false) rfl (fun _ => rfl) (fun z => rfl) ⟨s8, s9⟩
  obtain ⟨c, u0, u1, pk, h2, h3, h4, h5⟩ := N.rec_spin (f := fun z => AluOp.apply (.setp .ne 64 false) [AluOp.apply (.and 64) [z, 18446744069414584320], 34359738368]) hl hv ha hb (by simp) hS (fun z => by simp only [TState.set, ite_true])
  refine ⟨c, u0, u1, pk, h2, h4, fun z hz => ?_, ?_⟩
  · rw [h3]; exact congrArg some (ends_poll hz)
  · rw [h5]
    simp only [TState.adv, TState.set, Ne.symm s8, Ne.symm s9, ite_false, ite_true]
end World

/-! ## The words for the results -/

def x3273 : Term := .binary (.add 32) (.binary (.shl 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 5)) (.unary .mov (.var 2))
/-- That a lane is none of the first eight of block 0's epilogue. -/
def noneOf : Term := .unary (.not 1) (.binary (.and 1) (.binary (.setp .eq 32 false) (.unary .mov (.var 3)) (.lit 0)) (.binary (.setp .lt 32 false) x3273 (.lit 8)))
theorem back_lines : line 3273 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp 2577 64 0) [.reg 2578]) ∧ line 5799 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp 5153 64 0) [.reg 5154]) ∧
    line 5790 = (none, .ld .weak (.sp .param) 4 [5146] (.disp 4 64 584)) ∧ line 5795 = (none, .ld .weak (.sp .param) 8 [5151] (.disp 5150 64 8)) ∧ line 858 = (none, .st .weak (.sp .global) 8 (.disp 647 64 33536) [.imm 0]) := by decide +kernel
theorem back_terms : rd (bankAt 3273) (.disp 2577 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) x3273 (.lit 8))) (.lit 128)) 64 0) ∧ rd (bankAt 3273) (.reg 2578) = some (.lit 18446744073709551615) ∧
    rd (bankAt 5799) (.disp 5153 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 46420) (.lit 8))) (.var 46460)) (.lit 128)) 64 0) ∧ rd (bankAt 5799) (.reg 5154) = some (.lit 1) ∧
    rd (bankAt 5790) (.disp 4 64 584) = some (.lit 1049160) ∧ rd (bankAt 5795) (.disp 5150 64 8) = some (.disp (.binary (.add 64) (.lit 1048576) (.binary (.mulWide 32 false) x3273 (.lit 8))) 64 8) ∧
    rd (bankAt 858) (.disp 647 64 33536) = some (.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.binary (.add 32) (.unary .mov (.var 3)) (.lit 4294967295)) (.lit 8))) 64 33536) := by decide +kernel
theorem back_who : line 3268 = (some (2574, true), .bra 3274) ∧ look (bankAt 3268) 2574 = some noneOf ∧ headOf 3273 ≤ 3268 ∧ line 5788 = (some (2574, true), .bra 5800) ∧ look (bankAt 5788) 2574 = some noneOf ∧ headOf 5799 ≤ 5788 ∧
    line 855 = (some (645, true), .bra 875) ∧ look (bankAt 855) 645 = some (.binary (.setp .ne 32 false) (.var 284) (.lit 0)) ∧ headOf 858 = 829 := by decide +kernel
/-- The lines are of warps 8 to 15. -/
theorem back_role : ∀ p ∈ [3273, 5799], ∀ w < 16, ∀ r < 2, w < 8 → (roleAt p).testBit (2 * w + r) = false := by decide +kernel

theorem lane_eight {w l : Nat} (h : 8 ≤ w ∧ w < 16) (hl : l < 32) : ((w + 4294967288) % 2 ^ 32 * 2 ^ 5 % 2 ^ 32 + l) % 2 ^ 32 = 32 * (w - 8) + l := by omega
theorem back_addr {b s : Nat} (h : b + At.size ≤ 2 ^ 64) (hs : s < 8) : (((b + s % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 128) % 2 ^ 64 + 0) % 2 ^ 64 = b + At.back s := by unfold At.size at h; unfold At.back; omega
theorem done_addr {b b' r : Nat} (h : b + At.size ≤ 2 ^ 64) (h' : b' + At.size ≤ 2 ^ 64) (hr : r < 8) : ((((b + r % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + (b' + 2 ^ 64 - b) % 2 ^ 64) % 2 ^ 64 + 128) % 2 ^ 64 + 0) % 2 ^ 64 = b' + At.back r := by unfold At.size at *; unfold At.back; omega
theorem clear_addr {b c : Nat} (h : b + At.size ≤ 2 ^ 64) (hc : 1 ≤ c ∧ c < 148) : ((b + (c + 4294967295) % 2 ^ 32 % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 33536) % 2 ^ 64 = b + At.sum (c - 1) := by unfold At.size at h; unfold At.sum; omega

namespace World
/-- Block 0's first eight lanes of the epilogue. -/
theorem first_eight {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 3273 ∨ W.pc t i = 5799) : t.1.val = 0 ∧ wp t = 8 ∧ ln t < 8 ∧ x3273.eval (W.ρ t i) = ln t := by
  obtain ⟨l1, l2, l3, m1, m2, m3, -⟩ := back_who
  have hln := ln_lt t
  have hw16 := W.wp_lt t
  have hb : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by omega
  have h8 : 8 ≤ wp t := by
    by_contra hw
    have := role hi hp hb
    rw [back_role _ (by rcases h with h | h <;> rw [h] <;> decide) _ hw16 _ (rk_lt t) (by omega)] at this; cases this
  have ex : x3273.eval (W.ρ t i) = 32 * (wp t - 8) + ln t := by
    simp only [x3273, Term.eval, op_add, op_mov, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), (wp_num hi.le hp hb).1, ln_num hi.le]
    exact lane_eight ⟨h8, hw16⟩ hln
  have c : noneOf.eval (W.ρ t i) = 0 := by
    rcases h with h | h
    · exact passed_br hi.le h (by decide) l3 (by decide) l1 l2 (by decide) (by decide)
    · exact passed_br hi.le h (by decide) m3 (by decide) m1 m2 (by decide) (by decide)
  have hcta := W.set.cta t
  rw [show noneOf.eval (W.ρ t i) = AluOp.apply (.not 1) [AluOp.apply (.and 1) [AluOp.apply (.setp .eq 32 false) [AluOp.apply .mov [W.ρ t i 3], 0], AluOp.apply (.setp .lt 32 false) [x3273.eval (W.ρ t i), 8]]] from rfl, ex, op_mov, (tid_num hi.le).2, op_eq, op_lt] at c
  have e1 : t.1.val = 0 := by
    by_contra h0
    rw [ite_eq_right (by omega)] at c
    split at c <;> exact absurd c (by decide)
  have e2 : 32 * (wp t - 8) + ln t < 8 := by
    by_contra h0
    rw [ite_eq_right (show ¬(32 * (wp t - 8) + ln t) % 2 ^ 32 < 8 % 2 ^ 32 by omega)] at c
    split at c <;> exact absurd c (by decide)
  exact ⟨e1, by omega, by omega, by rw [ex]; omega⟩

/-- **-1 in the rank's own word for each rank.** -/
theorem at3273 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3273) : t.1.val = 0 ∧ wp t = 8 ∧ ln t < 8 ∧
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (At.back (ln t)) 8, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [2 ^ 64 - 1] 8) none u⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨h1, h2, h3, h4⟩ := first_eight hi hp (.inl hpc)
  obtain ⟨t1, t2, -⟩ := back_terms
  have ha : (W.st t i).val (env k t) (.disp 2577 64 0) = some (C.buffer k.r k.r + At.back (ln t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 3273 from hpc]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    rw [show (Term.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) x3273 (.lit 8))) (.lit 128)).eval (W.ρ t i) = AluOp.apply (.add 64) [AluOp.apply (.add 64) [W.ρ t i 1036, AluOp.apply (.mulWide 32 false) [x3273.eval (W.ρ t i), 8]], 128] from rfl,
      h4, op_add, op_add, op_wide32, buf_at hi.le hp (by omega) (by unfold tlen; omega)]
    exact congrArg some (back_addr (W.set.buf_low W.set.gpu).1 h3)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg 2578) (by rw [show (W.st t i).pc = 3273 from hpc]; exact t2)
  have hs : At.back (ln t) = 128 + 8 * ln t := rfl
  exact ⟨h1, h2, h3, N.rec_red1 ((congrArg line hpc).trans back_lines.1) rfl ha (W.set.bytes_buf t W.set.gpu (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)) hv⟩

/-- **1 in each rank's word for this one.** -/
theorem at5799 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5799) : t.1.val = 0 ∧ wp t = 8 ∧ ln t < 8 ∧
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k (ln t) (At.back k.r) 8, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [1] 8) none u⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨h1, h2, h3, -⟩ := first_eight hi hp (.inr hpc)
  obtain ⟨-, -, t1, t2, t3, t4, -⟩ := back_terms
  obtain ⟨-, l2, l3, l4, -⟩ := back_lines
  obtain ⟨p1, p2, p3⟩ := W.set.host.peers
  have hh : headOf 5799 ≤ 5788 := back_who.2.2.2.2.2.1
  -- the rank's own number
  have r1 : W.ρ t i 46420 = k.r := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 5790) (by omega) (by decide)
    have M := W.nx (List.getElem?_eq_getElem m1)
    have hv := rd_ok M.win M.lt32 M.on.2 (a := .disp 4 64 584) (by rw [show (W.st t _).pc = 5790 from m3]; exact t3)
    have h := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) (j := 3) (o := 584) m1 (hp _ m2) m3 l3 hv (by decide) (by decide) (by rfl) (by decide) (by rfl)
    rw [show (46420 : Nat) = ans 5790 0 from rfl, m4 0 (by decide), l3]
    change ((W.st t _).regs 5146).getD 0 = _
    rw [h, Option.getD_some]; exact p3
  have r2 : W.ρ t i 46460 = (C.buffer k.r (ln t) + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 5795) (by omega) (by decide)
    have hpm : W.Past t (i - (5799 - 5795)) := hp.mono (by omega)
    have M := W.nx (List.getElem?_eq_getElem m1)
    have ex : x3273.eval (W.ρ t (i - (5799 - 5795))) = ln t := by
      have hb : 24 ≤ W.pc t (i - (5799 - 5795)) ∧ W.pc t (i - (5799 - 5795)) < 6503 := by rw [m3]; decide
      simp only [x3273, Term.eval, op_add, op_mov, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), (wp_num m1.le hpm hb).1, ln_num m1.le]
      rw [lane_eight (by omega) (ln_lt t)]; omega
    have hv : (W.st t (i - (5799 - 5795))).val (env k t) (.disp 5150 64 8) = some (2 ^ 18 * (3 + 1) + 8 * (ln t + 1)) := by
      rw [rd_ok M.win M.lt32 M.on.2 (by rw [show (W.st t _).pc = 5795 from m3]; exact t4), show (8 : Int) = ((8 : Nat) : Int) from rfl, disp_eval]
      rw [show (Term.binary (.add 64) (.lit 1048576) (.binary (.mulWide 32 false) x3273 (.lit 8))).eval (W.ρ t (i - (5799 - 5795))) = AluOp.apply (.add 64) [1048576, AluOp.apply (.mulWide 32 false) [x3273.eval (W.ρ t (i - (5799 - 5795))), 8]] from rfl, ex, op_add, op_wide32]
      exact congrArg some (by omega)
    have h := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) m1 (hp _ m2) m3 l4 hv (by decide) (by omega) (by rfl) (by show _ ≤ 592; omega) (by rfl)
    rw [show (46460 : Nat) = ans 5795 0 from rfl, m4 0 (by decide), l4]
    change ((W.st t _).regs 5151).getD 0 = _
    rw [h, Option.getD_some]
    have := p2 (ln t) (by omega)
    rw [ite_eq_left h3] at this; exact this
  have hr := W.set.gpu
  have ha : (W.st t i).val (env k t) (.disp 5153 64 0) = some (C.buffer k.r (ln t) + At.back k.r) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5799 from hpc]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_wide32, r1, r2, buf_at hi.le hp (by omega) (by unfold tlen; omega)]
    exact congrArg some (done_addr (W.set.buf_low hr).1 (W.set.buf_low h3).1 hr)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg 5154) (by rw [show (W.st t i).pc = 5799 from hpc]; exact t2)
  have hs : At.back k.r = 128 + 8 * k.r := rfl
  exact ⟨h1, h2, h3, N.rec_red1 ((congrArg line hpc).trans l2) rfl ha (W.set.bytes_buf t h3 (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)) hv⟩

/-- **An expert's sum is cleared** by the block next after its number. -/
theorem at858 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 858) : (1 ≤ t.1.val ∧ t.1.val ≤ 48) ∧ wp t = 0 ∧ (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (At.sum (t.1.val - 1)) 8, .write .weak 0⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, -, -, -, -, -, l1, l2, l3⟩ := back_who
  obtain ⟨m1, m2, m3, -⟩ := (W.way t).at_ (i := i) (p := 858) (q := 850) hi.le hpc (by decide) (by rw [l3]; decide) (by decide)
  have hc := at851 (W := W) (t := t) (i := i - (858 - 850)) m3 (by rw [show W.pc t _ = 850 from m2]; decide)
  have hw : wp t = 0 := by
    have c := passed_br hi.le hpc (by decide) (by rw [l3]; decide) (by decide) l1 l2 (by decide) (by decide)
    have := W.wp_lt t
    simp only [Term.eval, op_ne, (wp_num hi.le hp (by omega)).1] at c
    by_contra h0
    rw [Nat.mod_eq_of_lt (show wp t < 2 ^ 32 by omega), ite_eq_left (by simpa using h0)] at c; cases c
  refine ⟨hc, hw, ?_⟩
  have hs : At.sum (t.1.val - 1) = 33536 + 8 * (t.1.val - 1) := rfl
  have ha : (W.st t i).val (env k t) (.disp 647 64 33536) = some (C.buffer k.r k.r + At.sum (t.1.val - 1)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 858 from hpc]; exact back_terms.2.2.2.2.2.2), show (33536 : Int) = ((33536 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_mov, op_wide32, (tid_num hi.le).2, buf_at hi.le hp (by omega) (by unfold tlen; omega)]
    exact congrArg some (clear_addr (W.set.buf_low W.set.gpu).1 (by omega))
  exact N.rec_st1 ((congrArg line hpc).trans back_lines.2.2.2.2) ha (W.set.bytes_buf t W.set.gpu (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)) rfl
end World
end Lachesis.MegaMoeEightGpus
