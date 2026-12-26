import Kernels.MegaMoe.OthersU
import Kernels.MegaMoe.FarewellM
import Kernels.MegaMoe.SlicesM

/-! # The launch's own signal

One thread of block 0 turns the word that the launches before have left, by their number, and waits until it is turned. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- How often the lane that signals has been at line 1155, by line; then the signal's address, and the test of whether it is up. -/
def x1155 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 876, 0), (891, 1156, 0), (1156, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
def sigA : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.and 64) (.unary (.cvt 64 32 false) (.binary (.shl 32) (.var 9252) (.lit 2))) (.lit 4))) (.lit 20)) 64 0
def sigB : Term := .binary (.setp .eq 32 false) (.binary (.and 32) (.binary (.shr 32 false) (.var 9252) (.lit 1)) (.lit 1)) (.lit 0)
theorem sig_lines : line 1144 = (none, .ld .weak (.sp .global) 4 [850] (.disp 174 64 16)) ∧ rd (bankAt 1144) (.disp 174 64 16) = some (.disp (.unary .mov (.var 1036)) 64 16) ∧
    line 1155 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 4 1 (.alu (.add 32)) (.disp 857 64 0) [.reg 859]) ∧ rd (bankAt 1155) (.disp 857 64 0) = some sigA ∧ rd (bankAt 1155) (.reg 859) = some (.ternary .selp (.lit 1) (.lit 4294967295) sigB) ∧
    line 1165 = (none, .spin (.strong .acquire .sys) (.sp .global) 4 866 (.disp 857 64 0) [(.setp .ne 32 false, 867, [.reg 866, .reg 865])] 867 true) ∧ rd (bankAt 1165) (.disp 857 64 0) = some sigA ∧
    rd (bankAt 1165) (.reg 865) = some (.binary (.xor 32) (.binary (.and 32) (.binary (.shr 32 false) (.var 9252) (.lit 1)) (.lit 1)) (.lit 1)) ∧
    line 1152 = (some (849, true), .bra 1156) ∧ look (bankAt 1152) 849 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 1)) (.lit 0)) := by decide +kernel
theorem sig_tabs : tabX 3 [(1142, 5923), (1152, 1156)] x1155 [(1155, 1)] = true ∧ domOk 1144 [(1145, 1170)] = true := by decide +kernel
theorem sigA_eval {ρ : Valuation} {b B : Nat} (h : ρ 9252 = b) (hB : ρ 1036 = B) (h64 : B + 371311872 ≤ 2 ^ 64) (hb : b < 2 ^ 32) : sigA.eval ρ = B + 20 + 4 * (b % 2) := by
  rw [sigA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, h, hB, op_add, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_and]
  have h1 : ((b * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 % 2 ^ 64) &&& 4 = 4 * (b % 2) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [show (b * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 / 2 ^ 2 % 2 = b % 2 by omega, h] <;> rfl
  rw [h1]; omega
theorem low_bit {ρ : Valuation} {b : Nat} (h : ρ 9252 = b) (hb : b < 2 ^ 32) : (Term.binary (.and 32) (.binary (.shr 32 false) (.var 9252) (.lit 1)) (.lit 1)).eval ρ = b / 2 % 2 := by
  simp only [Term.eval, h, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), op_and, Nat.and_one_is_mod]
  omega
/-- The signal turns: up when two launches have left it down, and down when two have left it up. -/
theorem sig_num {c m v y : Nat} (hv : m % 2 ^ 32 = v) (h : c % 2 = 0 ∧ v = (if c % 4 = 1 ∨ c % 4 = 2 then 1 else 0) ∨ c % 2 = 1 ∧ v = if c % 4 = 2 ∨ c % 4 = 3 then 1 else 0) (hy : y = if c / 2 % 2 = 0 then 1 else 4294967295) : (m % 2 ^ 32 + y) % 2 ^ 32 = 1 - c / 2 % 2 := by
  rw [hv]; subst hy
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> split <;> split <;> omega
theorem xor_bit {x : Nat} (h : x < 2) : AluOp.apply (.xor 32) [x, 1] = 1 - x := (by decide : ∀ x < 2, AluOp.apply (.xor 32) [x, 1] = 1 - x) x h

namespace World
/-- A word that only the launches before have written, read whole. -/
theorem old_word (W : World k d C) {r : W.E} {o v : Nat} (ho : (o, v) ∈ after C.before) (h28 : o + 4 ≤ 28) (hr : W.H.Reads r) (hf : W.H.fp r = gl k (bufA k + o) 4) (hi : ∀ w l, W.H.rf w l r → W.H.IsInit w) : ∃ m, W.H.rv r = .num m ∧ m % 2 ^ 32 = v % 2 ^ 32 := by
  obtain ⟨n, hn⟩ := head_read W hr fun l hl => by
    unfold Exec.In at hl; rw [hf] at hl
    obtain ⟨i, h1, h2⟩ := mem_gl hl
    exact ⟨o + i, by omega, by rw [← Nat.add_assoc]; exact h2⟩
  have byte : ∀ j < 4, n / 256 ^ j % 256 = v / 256 ^ j % 256 := fun j hj => by
    obtain ⟨e, l, hrf, hal, ⟨-, h1⟩ | ⟨u, j1, j2, b, rc, h1, -⟩⟩ := byte_from W hf hr hn (by omega) (by omega) hj
    · rw [h1 _ (KLaunch.Holds.init W.set.admits (W.set.host.words.1 _ ho) hj hal), Nat.mod_mod]
    · exact absurd (hi _ _ hrf) (not_init_own h1)
  exact ⟨n, hn, four_bytes (byte 0 (by decide)) (byte 1 (by decide)) (byte 2 (by decide)) (byte 3 (by decide))⟩

/-- Who writes a word at 16, 20 or 24. -/
theorem sig_writer {w : W.E} {l : Loc} {o q : Nat} (ho : 16 ≤ o ∧ o < 28) (hal : k.allocLoc 1 (bufA k + o) = some l) (hl : W.H.In w l) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev w = .own t (t, i) j (.acc b) ∧ i < (W.runs t).length ∧ (o < 20 ∧ W.pc t i = 1163 ∨ 20 ≤ o ∧ W.pc t i = 1155) := by
  obtain ⟨t, i, j, b, rc, h1, h2, h3, h4, ⟨st, h5, h5'⟩, h6⟩ := writer hl hi hw hal (by omega)
  have hil := (List.getElem?_eq_some_iff.1 h2).1
  refine ⟨t, i, j, b, h1, hil, ?_⟩
  rcases h6 with h6 | ⟨x, h6, h7, h8, h9⟩ | ⟨-, h6, -⟩
  · exfalso
    obtain ⟨w', ad, x', hln⟩ := zero_form (W.nx h2).lt h6.1
    obtain ⟨y4, v4, q1, q2, q3⟩ := store_fp W.set (W.nx h2) h3 hln rfl h5 h5'
    obtain rfl : ((ad, w' * 1) : Src Nat × Nat) = y4 := List.singleton_inj.1 q1
    obtain ⟨j3, q4, q5⟩ := q3 l (by simp only [Exec.In, Exec.fp, h1] at hl; exact hl)
    obtain ⟨x, h7, h8, h9, h10⟩ := put_low hil h4 (by rw [hln]; rfl) (y := (ad, w' * 1)) (by rw [hln]; exact .head _) q2 q4 (KLaunch.allocLoc_inj q5 hal) (by omega)
    have := (by decide +kernel : ∀ x ∈ headL, zeroSt x.1 = false) x h7
    rw [h8, h6.1] at this; cases this
  · have := puts_low x h6 (by omega)
    have := (by decide : ∀ x ∈ headL, (x.2.1 < 16 ∧ x.2.2 ≤ 16) ∨ (x.1 = 1163 ∧ x.2.1 = 16 ∧ x.2.2 = 20) ∨ (x.1 = 1155 ∧ x.2.1 = 20)) x this
    omega
  · omega

/-- What a thread of block 0 knows of the launches before, behind line 1144. -/
theorem before_known (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1145 ≤ W.pc t i ∧ W.pc t i < 1170) : W.ρ t i 9252 = C.before % 2 ^ 32 := by
  obtain ⟨l1, l2, -⟩ := sig_lines
  have T := W.way t
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom sig_tabs.2 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (T.pc_lt hi)
  have h1 : W.pc t j = 1144 := h1
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have N := W.nx (List.getElem?_eq_getElem hjl)
  have hva : (W.st t j).val (env k d t) (.disp 174 64 16) = some (bufA k + 16) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t j).pc = 1144 from h1]; exact l2), show (16 : Int) = ((16 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, buf hjl.le (hpj.mono (Nat.le_succ j)) (by omega) N.lt]; congr 1; omega
  obtain ⟨r, n, g1, g2⟩ := ld_head hjl hpj ((congrArg line h1).trans l1) hva (by omega) (by omega) (by omega) (by decide)
  obtain ⟨f1, f2, f3⟩ := read_facts g1
  have tr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, g1]
  obtain ⟨m, hm, hm'⟩ := old_word W (o := 16) (v := C.before % 2 ^ 32) (by simp [after]) (by decide) f2 f1 fun w l hrf => by
    by_contra hi0
    obtain ⟨q1, -, q2, q3⟩ := W.ha.wf.rf_wf _ _ _ hrf
    unfold Exec.In at q3; rw [f1] at q3
    obtain ⟨q, hq, hal⟩ := mem_gl q3
    obtain ⟨t', i', j', b, e1, e2, e3⟩ := sig_writer (q := 0) (o := 16 + q) (by omega) (by rw [← Nat.add_assoc]; exact hal) q2 hi0 q1
    have hpc' : W.pc t' i' = 1163 := by omega
    have hb : b.op.obj = false := by
      obtain ⟨_, _, rc, z1, z2, z3⟩ := own_pos e1
      cases z1
      obtain ⟨l2, ys, v', hrec⟩ := red_rec (W.nx z2) (valid_of_ev e1 (by simp) z2) ((congrArg line hpc').trans first_lines.2.2.1)
      obtain ⟨-, hb⟩ := rec_one e1 z2 (by rw [hrec])
      injection hb with hb; subst hb; rfl
    exact W.ha.not_cause_rf hrf (W.ha.base_cause (count_read e1 g1 hpc' h1 (tc_plain e1 hb) tr) (proxy_own g1 (by simp)) (proxy_thread e1 (.inr (.inr q1))))
  rw [f3] at hm
  have hn := Val.num.inj hm
  rw [show (9252 : Nat) = ans 1144 0 from rfl, T.hold_ans (K := 1144) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) hj hi.le (fun m h3 h4 h5 => by
    have := h2 m (by omega) (by omega)
    rw [h5] at this; revert this; decide), show ans 1144 0 = 9252 from rfl, ans_is W hjl (by decide) (by rw [h1]; decide), h1, l1]
  change ((W.st t (j + 1)).regs 850).getD 0 = _
  rw [g2, Option.getD_some, show 8 * 4 = 32 from rfl, hn, hm', Nat.mod_mod]

/-- **Nobody halts at the wait for the launch's own signal.** -/
theorem no_signal (S : W.Stopped) (hpc : W.pc t i = 1165) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hat⟩
  have hi := h.lt; have hp := h.past
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := sig_lines
  obtain ⟨w1, w2, w3⟩ := counts_one hi hp (by rw [hpc]; decide)
  obtain ⟨b, hb⟩ : ∃ b, b = C.before % 2 ^ 32 := ⟨_, rfl⟩
  have hb32 : b < 2 ^ 32 := hb ▸ Nat.mod_lt _ (by decide)
  have kb := before_known hi hp (by omega)
  rw [← hb] at kb
  -- its own update
  have shun : W.Shuns t [(1142, 5923), (1152, 1156)] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine shun_br (r := 846) (c := .binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) (by decide +kernel) (by decide +kernel) (fun i h1 _ _ => ?_) (by decide)
      simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).2, w1]; decide
    · refine shun_br l9 l10 (fun i h1 _ _ => ?_) (by decide)
      have h5 : t.2.val = 0 := by unfold wp at w2; unfold ln at w3; omega
      simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, h5]; decide
  obtain ⟨i5, g1, g2, -⟩ := (W.way t).nth (show 0 < cnt (W.st t) 1155 i by rw [cnt_at (a := 1) sig_tabs.1 (mask0 w2) shun hi hp (by rw [hpc]; rfl)]; exact Nat.one_pos)
  have g2 : W.pc t i5 = 1155 := g2
  have h5l : i5 < (W.runs t).length := g1.trans hi
  have hd : W.Done t i5 := hp i5 g1
  have k5 := before_known h5l (hp.mono g1.le) (by omega)
  rw [← hb] at k5
  have N5 := W.nx (List.getElem?_eq_getElem h5l)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨O, hO⟩ : ∃ O, O = 20 + 4 * (b % 2) := ⟨_, rfl⟩
  have O28 : 20 ≤ O ∧ O + 4 ≤ 28 ∧ O % 4 = 0 := by omega
  have a5 : (W.st t i5).val (env k d t) (.disp 857 64 0) = some (bufA k + O) := by
    rw [rd_ok N5.win N5.lt32 N5.on.2 (by rw [show (W.st t i5).pc = 1155 from g2]; exact l4), sigA_eval k5 (buf h5l.le (hp.mono g1.le) (by omega) N5.lt) h64 hb32]; congr 1; omega
  have ai : (W.st t i).val (env k d t) (.disp 857 64 0) = some (bufA k + O) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1165 from hpc]; exact l7), sigA_eval kb (buf hi.le hp (by omega) N.lt) h64 hb32]; congr 1; omega
  obtain ⟨z, y, y1, y2⟩ := one_red' W (List.getElem?_eq_getElem h5l) (done_step h5l hd) ((congrArg line g2).trans l3) a5 (by omega) (by omega) (by omega) (by decide)
  have hy : y = if b / 2 % 2 = 0 then 1 else 4294967295 := by
    rw [rd_ok N5.win N5.lt32 N5.on.2 (by rw [show (W.st t i5).pc = 1155 from g2]; exact l5)] at y1
    have h1 := Option.some.inj y1
    have h2 := low_bit k5 hb32
    simp only [Term.eval] at h2
    simp only [Term.eval, sigB, h2, op_eq, op_sel] at h1
    rw [← h1]
    rcases Nat.mod_two_eq_zero_or_one (b / 2) with h | h <;> rw [h] <;> rfl
  obtain ⟨e, he⟩ := hd ((own_of (List.getElem?_eq_getElem h5l)).2 (by rw [y2]; rfl) : ownAt W.runs t i5 0 0 = some _)
  have fe : W.H.fp e = gl k (bufA k + O) 4 := by simp only [Exec.fp, he, Ev.fp]
  have we : W.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]
  have re : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  have who : ∀ {w : W.E} {l : Loc}, l ∈ gl k (bufA k + O) 4 → W.H.In w l → W.H.Writes w → W.H.IsInit w ∨ w = e := fun {w l} hl hin hw => by
    by_cases hi0 : W.H.IsInit w
    · exact .inl hi0
    right
    obtain ⟨q, hq, hal⟩ := mem_gl hl
    obtain ⟨t', i', j', b', e1, e2, e3⟩ := sig_writer (q := 0) (o := O + q) (by omega) (by rw [← Nat.add_assoc]; exact hal) hin hi0 hw
    have hpc' : W.pc t' i' = 1155 := by omega
    obtain ⟨z1, z2, z3⟩ := counts_one e2 (past_of e1) (by rw [hpc']; decide)
    obtain rfl : t' = t := thr_ext (z1.trans w1.symm) (z2.trans w2.symm) (z3.trans w3.symm)
    have once : i' = i5 := (W.way t').visit_eq hpc' g2 (by
      rw [cnt_at (a := 0) sig_tabs.1 (mask0 w2) shun e2 (past_of e1) (by rw [hpc']; rfl), cnt_at (a := 0) sig_tabs.1 (mask0 w2) shun h5l (hp.mono g1.le) (by rw [g2]; rfl)])
    subst once
    obtain ⟨rfl, -⟩ := rec_one e1 (List.getElem?_eq_getElem h5l) y2
    exact own_one (List.getElem?_eq_getElem h5l) (by rw [y2]; rfl) e1 he
  obtain ⟨v, hv, hv1⟩ : ∃ v, (O, v) ∈ after C.before ∧ (C.before % 2 = 0 ∧ v = (if C.before % 4 = 1 ∨ C.before % 4 = 2 then 1 else 0) ∨ C.before % 2 = 1 ∧ v = if C.before % 4 = 2 ∨ C.before % 4 = 3 then 1 else 0) := by
    rcases Nat.mod_two_eq_zero_or_one C.before with h | h
    · exact ⟨_, by rw [show O = 20 by omega]; simp [after], .inl ⟨h, rfl⟩⟩
    · exact ⟨_, by rw [show O = 24 by omega]; simp [after], .inr ⟨h, rfl⟩⟩
  have hv32 : v < 2 := by rcases hv1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> split <;> decide
  obtain ⟨m, hm, hm'⟩ := old_word W hv O28.2.1 re fe fun w l hrf => by
    obtain ⟨q1, -, q2, q3⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rcases who (by unfold Exec.In at q3; rwa [fe] at q3) q2 q1 with h | rfl
    · exact h
    · exact (W.ha.rf_self hrf (not_init_own he)).elim
  obtain rfl : z = .num m := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hm
  have hval : W.H.wv e = .num (1 - C.before / 2 % 2) := by
    rw [show W.H.wv e = ((Upd.atom (.alu (.add 32)) [y % 2 ^ (8 * 4)] 4).eval (.num m)).getD (.num m) by simp only [Exec.wv, he, Exec.acc?, Op.rmw_mapR]]
    rw [show (Upd.atom (.alu (.add 32)) [y % 2 ^ (8 * 4)] 4).eval (.num m) = some (.num ((m % 2 ^ 32 + y % 2 ^ 32) % 2 ^ 32 % 2 ^ 32)) from rfl, Option.getD_some]
    have hc : b / 2 % 2 = C.before / 2 % 2 := by omega
    have hy32 : y % 2 ^ 32 = y := by rw [hy]; split <;> rfl
    rw [hy32, sig_num (c := C.before) (hm'.trans (Nat.mod_eq_of_lt (by omega))) hv1 (by rw [← hc]; exact hy)]
    congr 1; omega
  have r865 : (W.st t i).regs 865 = some (1 - b / 2 % 2) := by
    have h1 : (W.st t i).val (env k d t) (.reg 865) = _ := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 1165 from hpc]; exact l8)
    have h2 := low_bit kb hb32
    rw [show Term.eval (W.ρ t i) (.binary (.xor 32) (.binary (.and 32) (.binary (.shr 32 false) (.var 9252) (.lit 1)) (.lit 1)) (.lit 1)) = AluOp.apply (.xor 32) [(Term.binary (.and 32) (.binary (.shr 32 false) (.var 9252) (.lit 1)) (.lit 1)).eval (W.ρ t i), 1] from rfl, h2, xor_bit (Nat.mod_lt _ (by decide))] at h1
    exact h1
  obtain ⟨c, x, rfl, hc⟩ := h.spin hat ((congrArg line hpc).trans l6) (.inr ⟨865, rfl, by decide, r865⟩) ai (by omega) (by omega) (by omega) (by decide)
  obtain ⟨hlen, -⟩ := gl_at W (v := bufA k + O) (w := 4) (by omega) (by omega)
  have bits : ∀ l ∈ gl k (bufA k + O) 4, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨j, -, h5⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl
  refine h.number S bits (by intro h0; rw [h0] at hlen; cases hlen) fe hval (by rw [hlen]; omega) (fun w l hl hw => ?_) (hc _ ?_)
  · exact (who hl hw.2.1 hw.1).resolve_left (not_init_last hw we (by unfold Exec.In; rwa [fe]) (not_init_own he))
  · rw [show C.before / 2 % 2 = b / 2 % 2 by omega, op_ne, ite_eq_right (by simp)]
end World
end Lachesis.MegaMoe
