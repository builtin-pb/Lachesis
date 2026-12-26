import Kernels.MegaMoeEightGpus.FarewellFirst
import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.BufAt

/-! # The ranks' barrier and the count of the calls: what block 0 does at them

Block 0's warps 0 to 3 load the count of the calls (1056), which names the barrier's word and sign; lanes 0 to 7 of warp 0 signal, one to each rank (1072); lane 0 counts the call (1080) and waits for eight signals (1082). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The barrier's word, 0 or 4 bytes on, by the count of the calls. -/
def turnT : Term := .binary (.and 64) (.unary (.cvt 64 32 false) (.binary (.shl 32) (.var 8548) (.lit 2))) (.lit 4)
/-- Whether it counts up or down. -/
def signT : Term := .binary (.and 32) (.binary (.shr 32 false) (.var 8548) (.lit 1)) (.lit 1)
def tidOver (n : Nat) : Term := .binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit n)
theorem sig_lines : line 1056 = (none, .ld .weak (.sp .global) 4 [787] (.disp 187 64 16)) ∧ line 1068 = (none, .ld .weak (.sp .param) 8 [798] (.disp 797 64 8)) ∧
    line 1072 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 4 1 (.alu (.add 32)) (.disp 799 64 0) [.reg 801]) ∧ line 1080 = (none, .red (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 805 64 0) [.reg 806]) ∧
    line 1082 = (none, .spin (.strong .acquire .sys) (.sp .global) 4 808 (.disp 794 64 0) [(.xor 32, 809, [.reg 808, .reg 807]), (.setp .ne 32 false, 810, [.reg 809, .imm 8])] 810 true) := by decide +kernel
theorem sig_terms : rd (bankAt 1056) (.disp 187 64 16) = some (.disp (.unary .mov (.var 1036)) 64 16) ∧ rd (bankAt 1068) (.disp 797 64 8) = some (.disp (.binary (.add 64) (.lit 1048576) (.binary (.mulWide 32 false) (.unary .mov (.var 1)) (.lit 8))) 64 8) ∧
    rd (bankAt 1072) (.disp 799 64 0) = some (.disp (.binary (.add 64) (.var 8644) (.binary (.add 64) (.binary (.add 64) (.var 1036) turnT) (.lit 20))) 64 0) ∧
    rd (bankAt 1072) (.reg 801) = some (.ternary .selp (.lit 1) (.lit 4294967295) (.binary (.setp .eq 32 false) signT (.lit 0))) ∧
    rd (bankAt 1080) (.disp 805 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 16)) 64 0) ∧ rd (bankAt 1080) (.reg 806) = some (.lit 1) ∧
    rd (bankAt 1082) (.disp 794 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) turnT) (.lit 20)) 64 0) ∧ rd (bankAt 1082) (.reg 807) = some (.binary (.shl 32) signT (.lit 3)) := by decide +kernel
theorem sig_who : line 1055 = (some (784, true), .bra 6486) ∧ look (bankAt 1055) 784 = some noneFirst ∧ line 1065 = (some (795, true), .bra 1073) ∧ look (bankAt 1065) 795 = some (tidOver 7) ∧ line 1077 = (some (802, true), .bra 1084) ∧ look (bankAt 1077) 802 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 1)) (.lit 0)) ∧
    headOf 1072 = 1051 ∧ headOf 1080 = 1073 ∧ headOf 1082 = 1073 := by decide +kernel
theorem dom1055 : domOk 1055 [(1056, 1087)] = true := by decide +kernel
theorem dom1056 : domOk 1056 [(1057, 1087)] = true := by decide +kernel

namespace World
/-- The count of the calls is block 0's. -/
theorem in_first {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 1056 ≤ W.pc t i ∧ W.pc t i < 1087) : t.1.val = 0 := by
  have T := W.way t
  have hw : ∀ {q}, 1056 ≤ q ∧ q < 1087 → within [(1056, 1087)] q = true := fun h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom dom1055 hi.le (hw h) (by change W.pc t i < _; unfold tlen; omega)
  obtain ⟨l1, l2, -⟩ := sig_who
  have hjl : j < (W.runs t).length := by omega
  have c := (took_br hjl h1 l1 l2).2 (by
    intro h3
    have h4 := h2 (j + 1) (by omega) hj
    rw [show (W.st t (j + 1)).pc = _ from h3] at h4; cases h4)
  rw [none_first hjl.le] at c
  by_contra h0
  rw [ite_eq_right h0] at c; cases c

/-- The load of the count. -/
theorem at1056 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1056) : ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r At.calls 4, .read .weak .ret u⟩]], []⟩ ∧ (W.st t (i + 1)).regs 787 = some (u.loaded 4 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have ha : (W.st t i).val (env k t) (.disp 187 64 16) = some (C.buffer k.r k.r + At.calls) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1056 from hpc]; exact sig_terms.1), show (16 : Int) = ((16 : Nat) : Int) from rfl, disp_eval]
    have := (W.set.buf_low W.set.gpu).1
    simp only [Term.eval, op_mov, buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide), At.calls]
    unfold At.size at this
    exact congrArg some (Nat.mod_eq_of_lt (by omega))
  exact N.rec_ld1 ((congrArg line hpc).trans sig_lines.1) ha (W.set.bytes_buf t W.set.gpu (by decide) (by decide) (by decide) (by decide))

/-- The count. -/
theorem at1080 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1080) : t.1.val = 0 ∧ t.2.val = 0 ∧ ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r At.calls 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) none u⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, -, -, -, t1, t2, -⟩ := sig_terms
  obtain ⟨-, -, -, -, w1, w2, -, w3, -⟩ := sig_who
  have ha : (W.st t i).val (env k t) (.disp 805 64 0) = some (C.buffer k.r k.r + At.calls) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1080 from hpc]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    have := (W.set.buf_low W.set.gpu).1
    simp only [Term.eval, op_add, buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide), At.calls]
    unfold At.size at this
    exact congrArg some (by omega)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg 806) (by rw [show (W.st t i).pc = 1080 from hpc]; exact t2)
  have c := passed_br hi.le hpc (by decide) (by rw [w3]; decide) (by decide) w1 w2 (by decide) (by decide)
  refine ⟨in_first hi (by rw [hpc]; decide), ?_, N.rec_red1 ((congrArg line hpc).trans sig_lines.2.2.2.1) rfl ha (W.set.bytes_buf t W.set.gpu (by decide) (by decide) (by decide) (by decide)) hv⟩
  have h5 := W.set.tid t
  simp only [Term.eval, op_ne, op_mov, (tid_num hi.le).1] at c
  by_contra h0
  rw [Nat.mod_eq_of_lt (show t.2.val < 2 ^ 32 by omega), ite_eq_left (by simpa using h0)] at c; cases c

/-- **Whatever the launch writes in the count is its one add.** -/
theorem writes16 {e : W.E} (hm : W.Mine e) (hw : W.H.Writes e) {b : Nat} (hb : b < 4) (hin : W.H.In e (buf k (16 + b))) :
    ∃ (t : Thread k) (i : Nat) (u : Val), W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r At.calls 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) none u⟩) ∧ W.pc t i = 1080 := by
  obtain ⟨t, i, j, a, hev, y, hy, v, j', -, -, -, x, hx, h1, h2, h3⟩ := write_head hm hw W.set.gpu hin (by omega)
  have hi := in_run hev
  have hp := past_of hev
  have hpc : W.pc t i = 1056 ∨ W.pc t i = 1080 := by
    have key : ∀ x ∈ headT, x.2.1 < 20 → 16 < x.2.2 → x = (1056, 16, 20) ∨ x = (1080, 16, 20) := by decide
    rw [← h1]
    rcases key x hx (by omega) (by omega) with rfl | rfl <;> simp
  rcases hpc with hpc | hpc
  · obtain ⟨u, pk, hr, -⟩ := at1056 hi hp hpc
    obtain ⟨rfl, h4⟩ := sole_ev hev hi hr
    rw [h4] at hev; simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at hw
  · obtain ⟨-, -, u, hr⟩ := at1080 hi hp hpc
    obtain ⟨rfl, h4⟩ := sole_ev hev hi hr
    exact ⟨t, i, u, by rw [hev, h4], hpc⟩

/-- **The loads are before the add**: they are behind the barrier's fifth phase, and it is before its sixth. -/
theorem count_read {a b : W.E} {t u : Thread k} {i j ja jb : Nat} {x y : Ev Loc} (ha : W.H.ev a = .own t (t, i) ja x) (hb : W.H.ev b = .own u (u, j) jb y) (h1 : W.pc t i = 1080) (h2 : W.pc u j = 1056) (c1 : W.H.tcgen05 a = false) (c2 : W.H.tcgen05 b = false) : W.H.BasePath b a := by
  have hi := in_run ha
  have hj := in_run hb
  obtain ⟨g1, g2, -⟩ := at1080 hi (past_of ha) h1
  have g3 := in_first hj (by rw [h2]; decide)
  have hw : wp u < 4 := by
    have := role hj (past_of hb) (by rw [h2]; decide)
    rw [h2] at this
    by_contra hw
    have key : ∀ w < 16, ∀ r < 2, 4 ≤ w → (roleAt 1056).testBit (2 * w + r) = false := by decide +kernel
    rw [key _ (W.wp_lt u) _ (rk_lt u) (by omega)] at this; cases this
  have p1 := phase0 hi (by rw [h1]; decide) (a := 5) (by rw [h1]; rfl)
  have p2 := phase0 hj (by rw [h2]; decide) (a := 4) (by rw [h2]; rfl)
  have q1 := past851 hi (by rw [h1]; decide)
  have q2 := past851 hj (by rw [h2]; decide)
  rw [g1] at q1; rw [g3] at q2
  refine bar_cross (b := 0) hb ha (g3.trans g1.symm) ((by decide : ∀ w < 4, w ∈ barW 0) _ hw) (by unfold wp; rw [g2]; decide) (by rw [h2]; decide) ?_ c2 c1
  change cntL (barLs 0) _ _ < cntL (barLs 0) _ _
  omega

/-- **1056 reads how many calls have ended on these buffers.** -/
theorem calls_num (U : W.X.Each Uses) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1056) : (W.st t (i + 1)).regs 787 = some ((C.before + k.j) % 2 ^ 32) := by
  have hp' := hp.mono (Nat.le_succ i)
  obtain ⟨u, pk, h1, h2⟩ := at1056 hi hp' hpc
  obtain ⟨r, hr⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 0 0 = some _)
  have hf : W.H.fp r = wordAt k.r 16 4 := fp_word W.set.gpu hr
  have hrv : W.H.rv r = u := by simp [Exec.rv, Exec.acc?, hr, Op.rv?, Op.mapR]
  have h3 := stands_value U B.calls (fun b hb => by unfold Shared At.token At.sharedInner At.size; omega) ⟨t, by simp [Exec.thOf, hr]⟩ (by simp [Exec.Reads, Exec.acc?, hr, Op.reads, Op.mapR]) hf fun w l hrf hm => by
    obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rw [Exec.In, hf] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    obtain ⟨t', i', v, h4, h5⟩ := writes16 hm g1 hb g3
    have p := count_read h4 hr h5 hpc (by simp [Exec.tcgen05, h4]) (by simp [Exec.tcgen05, hr])
    exact W.ha.not_cause_rf hrf (W.ha.base_cause p (proxy_own hr (by simp)) (proxy_own h4 (by simp)) (by simp [Exec.address, h4, hr, Ev.fp]))
  rw [h2, ← hrv, h3]
  simp only [Val.loaded]
  congr 1; omega
/-- The count, as the lanes behind the load have it. -/
theorem calls_at (U : W.X.Each Uses) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1057 ≤ W.pc t i ∧ W.pc t i < 1087) : W.ρ t i 8548 = (C.before + k.j) % 2 ^ 32 := by
  obtain ⟨j, h1, h2, h3⟩ := W.given_at dom1056 (by decide) hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (by unfold tlen; omega) (n := 0) (x := 787) (by rw [sig_lines.1]; rfl) (by decide)
  rw [show (8548 : Nat) = ans 1056 0 from rfl, h3, calls_num U B (by omega) (hp.mono h1) h2]; rfl

theorem and_four (n : Nat) : AluOp.apply (.and 64) [AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [n, 2]], 4] = 4 * (n % 2) := by
  rw [op_and, op_cvt, op_shl _ _ _ (by decide) (by decide), show (4 : Nat) = 2 ^ 2 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [decide_eq_false (by omega), h]; rfl
  · rw [decide_eq_true (by omega), h]; rfl
theorem and_one (n : Nat) : AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [n % 2 ^ 32, 1], 1] = n / 2 % 2 := by
  rw [op_and, op_shr _ _ _ (by decide) (by decide), Nat.and_one_is_mod]; omega
theorem sign_val {m : Nat} (h : m < 2) : (if (if m % 2 ^ 32 = 0 % 2 ^ 32 then 1 else 0) = 0 then 4294967295 else 1) % 2 ^ (8 * 4) = if m = 0 then 1 else 2 ^ 32 - 1 := by interval_cases m <;> rfl
/-- What ends the wait: the number that eight signals leave. -/
theorem ends_wait {m z : Nat} (h : m < 2) (hz : z < 2 ^ 32) : (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.xor 32) [z, AluOp.apply (.shl 32) [m, 3]], 8] == 0) = decide (z = if m = 0 then 8 else 0) := by
  have h1 : AluOp.apply (.xor 32) [z, AluOp.apply (.shl 32) [m, 3]] = (z ^^^ AluOp.apply (.shl 32) [m, 3]) % 2 ^ 32 := rfl
  have hs : m * 2 ^ 3 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : z ^^^ (m * 2 ^ 3 % 2 ^ 32) = 8 ↔ z = 8 ^^^ (m * 2 ^ 3 % 2 ^ 32) := ⟨fun h => by rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], fun h => by rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
  have h3 : 8 ^^^ (m * 2 ^ 3 % 2 ^ 32) = if m = 0 then 8 else 0 := by interval_cases m <;> rfl
  rw [op_ne, h1, op_shl _ _ _ (by decide) (by decide), Nat.mod_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hz hs), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← h3, ← h2]
  by_cases h4 : z ^^^ (m * 2 ^ 3 % 2 ^ 32) = 8
  · rw [h4]; decide
  · rw [ite_eq_left (by rw [show 8 % 2 ^ 32 = 8 from rfl]; exact h4)]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h4⟩
theorem turn_num {ρ : Valuation} {n : Nat} (h : ρ 8548 = n % 2 ^ 32) : turnT.eval ρ = 4 * (n % 2) ∧ signT.eval ρ = n / 2 % 2 := by
  constructor
  · simp only [turnT, Term.eval, and_four, h]; omega
  · simp only [signT, Term.eval, h, and_one]

theorem addr1072 {b b' x : Nat} (h : b + At.size ≤ 2 ^ 64) (h' : b' + At.size ≤ 2 ^ 64) (hx : x < 2) : (((b' + 2 ^ 64 - b) % 2 ^ 64 + (((b + 4 * x) % 2 ^ 64 + 20) % 2 ^ 64)) % 2 ^ 64 + 0) % 2 ^ 64 = b' + (20 + 4 * x) := by unfold At.size at *; omega
theorem addr1082 {b x : Nat} (h : b + At.size ≤ 2 ^ 64) (hx : x < 2) : (((b + 4 * x) % 2 ^ 64 + 20) % 2 ^ 64 + 0) % 2 ^ 64 = b + (20 + 4 * x) := by unfold At.size at *; omega

/-- What a parameter's load at line 1068 gives: how far off the buffer of the lane's rank lies. -/
theorem peer1068 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1068) (h8 : t.2.val < 8) : (W.st t (i + 1)).regs 798 = some ((C.buffer k.r t.2.val + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hp' := hp.mono (Nat.le_succ i)
  have ha : (W.st t i).val (env k t) (.disp 797 64 8) = some (2 ^ 18 * (3 + 1) + 8 * (t.2.val + 1)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1068 from hpc]; exact sig_terms.2.1), show (8 : Int) = ((8 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, (tid_num hi.le).1]
    exact congrArg some (by omega)
  have h := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) hi (hp i (Nat.lt_succ_self i)) hpc sig_lines.2.1 ha (by decide) (by omega) (by rfl) (by show _ ≤ 592; omega) (by rfl)
  rw [h]
  have := W.set.host.peers.2.1 t.2.val (by omega)
  rw [ite_eq_left h8] at this; exact congrArg some this

/-- **A signal** to the rank of the lane's number. -/
theorem at1072 (U : W.X.Each Uses) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1072) : t.1.val = 0 ∧ t.2.val < 8 ∧
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k t.2.val (At.signal (C.turn k.j)) 4, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 32)) [if C.up k.j then 1 else 2 ^ 32 - 1] 4) none u⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, -, t1, t2, -⟩ := sig_terms
  obtain ⟨-, -, w1, w2, -, -, w3, -⟩ := sig_who
  have h5 := W.set.tid t
  have h8 : t.2.val < 8 := by
    have c := passed_br hi.le hpc (by decide) (by rw [w3]; decide) (by decide) w1 w2 (by decide) (by decide)
    simp only [tidOver, Term.eval, op_gt, op_mov, (tid_num hi.le).1] at c
    by_contra h0
    rw [Nat.mod_eq_of_lt (show t.2.val < 2 ^ 32 by omega), ite_eq_left (by omega)] at c; cases c
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 1068) (by rw [w3]; decide) (by decide)
  have h6 := peer1068 m1 (hp.mono (by omega)) m3 h8
  have h7 : W.ρ t i 8644 = (C.buffer k.r t.2.val + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
    rw [show (8644 : Nat) = ans 1068 0 from rfl, m4 0 (by decide), sig_lines.2.1]
    change ((W.st t _).regs 798).getD 0 = _
    rw [h6, Option.getD_some]
  obtain ⟨n1, n2⟩ := turn_num (calls_at U B hi hp (by rw [hpc]; decide))
  have b1 := (W.set.buf_low W.set.gpu).1
  have b2 := (W.set.buf_low h8).1
  have ha : (W.st t i).val (env k t) (.disp 799 64 0) = some (C.buffer k.r t.2.val + At.signal (C.turn k.j)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1072 from hpc]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, h7, n1, buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)]
    exact congrArg some (addr1072 b1 b2 (Nat.mod_lt _ (by decide)))
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg 801) (by rw [show (W.st t i).pc = 1072 from hpc]; exact t2)
  refine ⟨in_first hi (by rw [hpc]; decide), h8, ?_⟩
  have hs : At.signal (C.turn k.j) = 20 + 4 * ((C.before + k.j) % 2) := rfl
  obtain ⟨u, h9⟩ := N.rec_red1 ((congrArg line hpc).trans sig_lines.2.2.1) rfl ha (W.set.bytes_buf t h8 (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)) hv
  refine ⟨u, ?_⟩
  rw [h9]
  simp only [Term.eval, n2, op_sel, op_eq]
  rw [sign_val (Nat.mod_lt _ (by decide))]
  rfl

/-- **The wait for eight signals.** -/
theorem at1082 (U : W.X.Each Uses) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1082) : t.1.val = 0 ∧ t.2.val = 0 ∧
    ∃ (c : Cond) (u0 u1 : Val), (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (At.signal (C.turn k.j)) 4, .read (.strong .acquire .sys) (.test c) u0⟩], [.acc ⟨bytesOf k k.r (At.signal (C.turn k.j)) 4, .read (.strong .acquire .sys) (.wait c) u1⟩]], []⟩ ∧
      (∃ b q, c = .exits b q true) ∧ ∀ z < 2 ^ 32, c.eval (.num z) = some (decide (z = if C.up k.j then 8 else 0)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, -, -, -, -, -, t1, t2⟩ := sig_terms
  obtain ⟨-, -, -, -, w1, w2, -, -, w3⟩ := sig_who
  have h5 := W.set.tid t
  have h0 : t.2.val = 0 := by
    have c := passed_br hi.le hpc (by decide) (by rw [w3]; decide) (by decide) w1 w2 (by decide) (by decide)
    simp only [Term.eval, op_ne, op_mov, (tid_num hi.le).1] at c
    by_contra h0
    rw [Nat.mod_eq_of_lt (show t.2.val < 2 ^ 32 by omega), ite_eq_left (by simpa using h0)] at c; cases c
  refine ⟨in_first hi (by rw [hpc]; decide), h0, ?_⟩
  obtain ⟨n1, n2⟩ := turn_num (calls_at U B hi hp (by rw [hpc]; decide))
  have b1 := (W.set.buf_low W.set.gpu).1
  have ha : (W.st t i).val (env k t) (.disp 794 64 0) = some (C.buffer k.r k.r + At.signal (C.turn k.j)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1082 from hpc]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, n1, buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)]
    exact congrArg some (addr1082 b1 (Nat.mod_lt _ (by decide)))
  have hs : At.signal (C.turn k.j) = 20 + 4 * ((C.before + k.j) % 2) := rfl
  have hb := W.set.bytes_buf t W.set.gpu (o := At.signal (C.turn k.j)) (w := 4) (by rw [hs]; unfold At.size; omega) (by decide) (by decide) (by rw [hs]; omega)
  have hl := (congrArg line hpc).trans sig_lines.2.2.2.2
  have hv := spin_valid hi hp (by omega) hl W.set.gpu (by decide) (by decide) (by rw [hs]; unfold At.size; omega) (by rw [hs]; omega) ha
  have h1 := rd_ok N.win N.lt32 N.on.2 (a := .reg 807) (by rw [show (W.st t i).pc = 1082 from hpc]; exact t2)
  have hS := iter_two (e := env k t) (s := W.st t i) (u := 808) (y := 809) (x := 810) (m := 8) (n := (Term.binary (.shl 32) signT (.lit 3)).eval (W.ρ t i)) (b := .reg 807) (o := .xor 32) (c := .ne) (w := 32) (sg := false) rfl (fun _ => rfl)
    (fun z => by change (if (807 : Nat) = 808 then some z else (W.st t i).regs 807) = _; rw [ite_eq_right (by decide)]; exact h1) (by decide)
  obtain ⟨c, u0, u1, -, h2, h3, h4, -⟩ := N.rec_spin (f := fun z => AluOp.apply (.setp .ne 32 false) [AluOp.apply (.xor 32) [z, (Term.binary (.shl 32) signT (.lit 3)).eval (W.ρ t i)], 8]) hl hv ha hb (by simp) hS (fun z => by simp only [TState.set, ite_true])
  refine ⟨c, u0, u1, h2, h4, fun z hz => ?_⟩
  rw [h3, show (Term.binary (.shl 32) signT (.lit 3)).eval (W.ρ t i) = AluOp.apply (.shl 32) [signT.eval (W.ρ t i), 3] from rfl, n2, ends_wait (Nat.mod_lt _ (by decide)) hz]
  rfl
end World
end Lachesis.MegaMoeEightGpus
