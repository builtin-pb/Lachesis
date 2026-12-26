import Kernels.MegaMoe.OthersW
import Kernels.MegaMoe.SlicesM

/-! # The last words: who waits for the epilogue's end, and for the launch's own signal -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

/-- The test by which one thread of the launch adds to the last word. -/
def firstE : Term := .unary (.not 1) (.binary (.and 1) (.binary (.setp .eq 32 false) (.unary .mov (.var 3)) (.lit 0)) (.binary (.setp .eq 32 false) (.binary (.shl 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 5)) (.unary (.neg 32) (.unary .mov (.var 2)))))
theorem mark_lines : line 2750 = (some (2118, true), .bra 2754) ∧ look (bankAt 2750) 2118 = some firstE ∧ line 5420 = (some (2118, true), .bra 5427) ∧ look (bankAt 5420) 2118 = some firstE ∧ headOf 2753 ≤ 2750 ∧ headOf 5426 ≤ 5420 ∧ Nat.div (roleAt 2753) (2 ^ 16) * 2 ^ 16 = roleAt 2753 ∧ Nat.div (roleAt 5426) (2 ^ 16) * 2 ^ 16 = roleAt 5426 := by decide +kernel
theorem mark_reds : line 2753 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp 2119 64 0) [.reg 2120]) ∧ rd (bankAt 2753) (.disp 2119 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 128)) 64 0) ∧ rd (bankAt 2753) (.reg 2120) = some (.lit 18446744073709551615) ∧
    line 5426 = (none, .red (.strong (.relaxed, .release) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp 4943 64 0) [.reg 4944]) ∧ rd (bankAt 5426) (.disp 4943 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 43468) (.lit 8))) (.lit 128)) 64 0) ∧ rd (bankAt 5426) (.reg 4944) = some (.lit 1) ∧
    line 5473 = (none, .spin (.strong .acquire .sys) (.sp .global) 8 4985 (.disp 4983 64 0) [(.setp .ne 64 false, 4986, [.reg 4985, .imm 0])] 4986 true) := by decide +kernel
theorem mark_tabs : tabX 196608 [(2750, 2754)] e2753 [(2753, 1)] = true ∧ tabX 196608 [] e2758 [(2758, 1)] = true ∧ behindOk 196608 e2758 e2753 = true ∧ tabX 196608 [(5420, 5427)] e5426 [(5426, 1)] = true ∧ tabX 196608 [] e5419 [(5419, 1)] = true ∧ behindOk 196608 e5419 e5426 = true := by decide +kernel
theorem first_is {c w l : Nat} (hc : c < 148) (hw : 8 ≤ w ∧ w < 16) (hl : l < 32) : (AluOp.apply (.not 1) [AluOp.apply (.and 1) [AluOp.apply (.setp .eq 32 false) [c, 0], AluOp.apply (.setp .eq 32 false) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [w, 4294967288], 5], AluOp.apply (.neg 32) [l]]]] = 0) ↔ c = 0 ∧ w = 8 ∧ l = 0 := by
  have h1 : AluOp.apply (.setp .eq 32 false) [c, 0] = if c = 0 then 1 else 0 := by rw [op_eq]; congr 1; exact propext (by omega)
  have h2 : (w + 4294967288) % 2 ^ 32 = w - 8 := by omega
  rw [h1, op_add, h2, op_shl _ _ _ (by decide) (by decide), op_neg _ _ (by omega), op_eq]
  by_cases h3 : (w - 8) * 2 ^ 5 % 2 ^ 32 % 2 ^ 32 = (2 ^ 32 - l) % 2 ^ 32 % 2 ^ 32
  · have : w = 8 ∧ l = 0 := by omega
    rw [ite_eq_left h3]
    by_cases h0 : c = 0
    · rw [ite_eq_left h0]; exact ⟨fun _ => ⟨h0, this⟩, fun _ => rfl⟩
    · rw [ite_eq_right h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h0⟩
  · have : ¬(w = 8 ∧ l = 0) := fun h => h3 (by rw [h.1, h.2]; decide)
    rw [ite_eq_right h3]
    refine ⟨fun h => ?_, fun h => absurd h.2 this⟩
    split at h <;> exact absurd h (by decide)
theorem count_down0 : (Upd.atom (.alu (.add 64)) [18446744073709551615 % 2 ^ (8 * 8)] 8).eval (.num 0) = some (.num 18446744073709551615) ∧ (Upd.atom (.alu (.add 64)) [1 % 2 ^ (8 * 8)] 8).eval (.num 18446744073709551615) = some (.num 0) := by decide

/-- What the first addition leaves. -/
def downed : Nat := 18446744073709551615
theorem count_down : (Upd.atom (.alu (.add 64)) [18446744073709551615 % 2 ^ (8 * 8)] 8).eval (.num 0) = some (.num downed) ∧ (Upd.atom (.alu (.add 64)) [1 % 2 ^ (8 * 8)] 8).eval (.num downed) = some (.num 0) ∧ downed < 2 ^ (8 * 8) := ⟨count_down0.1, count_down0.2, by decide⟩
attribute [irreducible] downed

namespace World
theorem first_eval (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i) (hw : 8 ≤ wp t) : firstE.eval (W.ρ t i) = 0 ↔ t.1.val = 0 ∧ wp t = 8 ∧ ln t = 0 := by
  have h1 : W.ρ t i 284 = wp t := (fit hi hp h24).1.base 284 rfl
  simp only [firstE, Term.eval, op_mov, blk_num hi, ln_num hi, h1]
  exact first_is (W.set.cta t) ⟨hw, W.wp_lt t⟩ (ln_lt t)

/-- Who adds to the last word is one thread of the launch. -/
theorem mark_who (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2753 ∨ W.pc t i = 5426) : t.1.val = 0 ∧ wp t = 8 ∧ ln t = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := mark_lines
  have hw : 8 ≤ wp t := by
    have hr := role hi hp (by omega)
    by_contra hc
    have h1 : roleAt (W.pc t i) / 2 ^ 16 * 2 ^ 16 = roleAt (W.pc t i) := by rcases hpc with h | h <;> rw [h] <;> assumption
    rw [← h1, Nat.mul_comm, Nat.testBit_two_pow_mul] at hr
    have := rk_lt t
    simp only [show ¬16 ≤ 2 * wp t + rk t by omega, decide_false, Bool.false_and] at hr; cases hr
  have key : ∀ {p q tgt : Nat}, W.pc t i = p → headOf p ≤ q → q < p → p < len → 24 ≤ q → line q = (some (2118, true), .bra tgt) → look (bankAt q) 2118 = some firstE → tgt ≠ q + 1 → firstE.avoids (ans q 0) (ans p 8) = true → t.1.val = 0 ∧ wp t = 8 ∧ ln t = 0 := fun {p q tgt} h h1 h2 h3 h4 h5 h6 h7 h8 => by
    have h9 := (W.way t).passed1 (i := i) hi.le h h3 h1 h2 h5 h6 h8
    exact (first_eval hi.le hp (by omega) hw).1 h9
  rcases hpc with h | h
  · exact key h a5 (by decide) (by decide) (by decide) a1 a2 (by decide) (by decide)
  · exact key h a6 (by decide) (by decide) (by decide) a3 a4 (by decide) (by decide)

/-- What the two additions are. -/
theorem mark_rec (hi : i < (W.runs t).length) (hd : W.Done t i) (hp : W.Past t i) {p y : Nat} (hx : p = 2753 ∧ y = 18446744073709551615 ∨ p = 5426 ∧ y = 1) (hpc : W.pc t i = p) :
    ∃ z, (W.runs t)[i].own = [[.acc ⟨exw k 128 0, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [y % 2 ^ (8 * 8)] 8) none z⟩]] := by
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := mark_reds
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hv := done_step hi hd
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hb := buf hi.le hp (by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega) N.lt
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ha : (W.st t i).val (env k d t) (.disp 2119 64 0) = some (bufA k + 128) := by
      rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 2753 from hpc]; exact b2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, hb]; congr 1; omega
    obtain ⟨z, y, h1, h2⟩ := one_red' W hr hv ((congrArg line hpc).trans b1) ha (by omega) (by omega) (by omega) (by decide)
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 2753 from hpc]; exact b3)] at h1
    cases h1
    exact ⟨z, h2⟩
  · have hpar : W.ρ t i 43468 = 0 := by
      obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 5421) (by decide +kernel) (by decide)
      have h1 := World.param p5421 m1 (hp _ m2) (hp.mono m2.le) m3
      rw [show (43468 : Nat) = ans 5421 0 from rfl, m4 0 (by decide), show (Instr.dsts (line 5421).2)[0]? = some 4940 from by decide +kernel, Option.bind_some, h1, show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; rfl
    have ha : (W.st t i).val (env k d t) (.disp 4943 64 0) = some (bufA k + 128) := by
      rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5426 from hpc]; exact b5), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, op_wide32, hb, hpar]; congr 1; omega
    obtain ⟨z, y, h1, h2⟩ := one_red' W hr hv ((congrArg line hpc).trans b4) ha (by omega) (by omega) (by omega) (by decide)
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5426 from hpc]; exact b6)] at h1
    cases h1
    exact ⟨z, h2⟩

theorem mark_shun (hc : t.1.val = 0) (hw : wp t = 8) (h0 : ln t = 0) : W.Shuns t [(2750, 2754)] ∧ W.Shuns t [(5420, 5427)] := by
  obtain ⟨a1, a2, a3, a4, -⟩ := mark_lines
  constructor <;> intro x hx <;> rw [List.mem_singleton.1 hx]
  · exact shun_br a1 a2 (fun i h1 h2 h3 => (first_eval h1.le h2 (by omega) (by omega)).2 ⟨hc, hw, h0⟩) (by decide)
  · exact shun_br a3 a4 (fun i h1 h2 h3 => (first_eval h1.le h2 (by omega) (by omega)).2 ⟨hc, hw, h0⟩) (by decide)

theorem red_is {x : W.E} {t : Thread k} {r : Thread k × Nat} {j y : Nat} {z : Val} (h : W.H.ev x = .own t r j (.acc ⟨exw k 128 0, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [y] 8) none z⟩)) :
    W.H.fp x = exw k 128 0 ∧ W.H.Reads x ∧ W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.tcgen05 x = false ∧ W.H.proxy x = .generic ∧ W.H.rv x = z ∧ W.H.wv x = ((Upd.atom (.alu (.add 64)) [y] 8).eval z).getD z :=
  ⟨by simp only [Exec.fp, h, Ev.fp], by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes], not_init_own h, by simp [Exec.tcgen05, h], proxy_own h (by simp), by simp [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR], by simp only [Exec.wv, h, Exec.acc?, Op.rmw_mapR]⟩

/-- **The last word is written twice**, by one thread, down and up again. -/
def Marks (W : World k d C) : Prop := ∃ (u : Thread k) (im ip : Nat) (em ep : W.E) (zm zp : Val), im < ip ∧ W.H.ev em = .own u (u, im) 0 (.acc ⟨exw k 128 0, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [18446744073709551615 % 2 ^ (8 * 8)] 8) none zm⟩) ∧ W.H.ev ep = .own u (u, ip) 0 (.acc ⟨exw k 128 0, .rmw (.strong (.relaxed, .release) .sys) (.atom (.alu (.add 64)) [1 % 2 ^ (8 * 8)] 8) none zp⟩) ∧
    ∀ {w : W.E} {l : Loc}, l ∈ exw k 128 0 → W.H.In w l → W.H.Writes w → W.H.IsInit w ∨ w = em ∨ w = ep
/-- So it is where that thread comes to both lines. -/
theorem marks_of {im ip : Nat} (u1 : u.1.val = 0) (u2 : wp u = 8) (u3 : ln u = 0) (g1 : im < (W.runs u).length) (g2 : W.Past u (im + 1)) (g3 : W.pc u im = 2753) (k1 : ip < (W.runs u).length) (k2 : W.Past u (ip + 1)) (k3 : W.pc u ip = 5426) : W.Marks := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mark_tabs
  obtain ⟨s1, s2⟩ := mark_shun u1 u2 u3
  have hm : (196608 : Nat).testBit (2 * wp u + rk u) = true := by rw [u2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt u)
  have once1 : ∀ {i}, i < (W.runs u).length → W.Past u i → W.pc u i = 2753 → i = im := fun h1 h2 h3 => (W.way u).visit_eq h3 g3 (by
    rw [cnt_at (a := 0) m1 hm s1 h1 h2 (by rw [h3]; rfl), cnt_at (a := 0) m1 hm s1 g1 (g2.mono (Nat.le_succ _)) (by rw [g3]; rfl)])
  have once2 : ∀ {i}, i < (W.runs u).length → W.Past u i → W.pc u i = 5426 → i = ip := fun h1 h2 h3 => (W.way u).visit_eq h3 k3 (by
    rw [cnt_at (a := 0) m4 hm s2 h1 h2 (by rw [h3]; rfl), cnt_at (a := 0) m4 hm s2 k1 (k2.mono (Nat.le_succ _)) (by rw [k3]; rfl)])
  have hlt : im < ip := by
    have := cnt_at (a := 1) m1 hm s1 k1 (k2.mono (Nat.le_succ _)) (by rw [k3]; rfl)
    obtain ⟨j, q1, q2, -⟩ := (W.way u).nth (show 0 < cnt (W.st u) 2753 ip by omega)
    rw [← once1 (q1.trans k1) (k2.mono (by omega)) q2]; exact q1
  have dm : W.Done u im := g2 im (Nat.lt_succ_self _)
  have dp : W.Done u ip := k2 ip (Nat.lt_succ_self _)
  obtain ⟨zm, rm⟩ := mark_rec g1 dm (g2.mono (Nat.le_succ _)) (.inl ⟨rfl, rfl⟩) g3
  obtain ⟨zp, rp⟩ := mark_rec k1 dp (k2.mono (Nat.le_succ _)) (.inr ⟨rfl, rfl⟩) k3
  obtain ⟨em, hem⟩ := dm ((own_of (List.getElem?_eq_getElem g1)).2 (by rw [rm]; rfl) : ownAt W.runs u im 0 0 = some _)
  obtain ⟨ep, hep⟩ := dp ((own_of (List.getElem?_eq_getElem k1)).2 (by rw [rp]; rfl) : ownAt W.runs u ip 0 0 = some _)
  -- nobody else writes the word
  refine ⟨u, im, ip, em, ep, zm, zp, hlt, hem, hep, fun {w l} hl hin hw => ?_⟩
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨q, hq, hal⟩ := exw_mem hl
  have hal : k.allocLoc 1 (bufA k + (128 + q)) = some l := by rw [show 128 + q = 128 + 8 * 0 + q by omega]; exact hal
  obtain ⟨t', i', j', y, rc, e1, e2, e3, e4, ⟨st, e5, e5'⟩, e6 | ⟨y', e6, e7, e8, e9⟩ | ⟨-, e6, -⟩⟩ := writer hin hi hw hal (by omega)
  · exfalso
    have hil := (List.getElem?_eq_some_iff.1 e2).1
    obtain ⟨w', ad, x', hln⟩ := zero_form (W.nx e2).lt e6.1
    obtain ⟨y4, v4, q1, q2, q3⟩ := store_fp W.set (W.nx e2) e3 hln rfl e5 e5'
    obtain rfl : ((ad, w' * 1) : Src Nat × Nat) = y4 := List.singleton_inj.1 q1
    obtain ⟨j3, q4, q5⟩ := q3 l (by simp only [Exec.In, Exec.fp, e1] at hin; exact hin)
    exact (zero_split hil e4 e6.1 hln q2 (by simpa using q4) (KLaunch.allocLoc_inj q5 hal)).1 ⟨by omega, by omega⟩
  · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 128 ∨ 136 ≤ x.2.1 ∨ x.1 = 2753 ∨ x.1 = 5426) y' e6
    have hil := (List.getElem?_eq_some_iff.1 e2).1
    have hp5 : W.pc t' i' = 2753 ∨ W.pc t' i' = 5426 := by omega
    obtain ⟨w1, w2, w3⟩ := mark_who hil e4 hp5
    obtain rfl : t' = u := thr_ext (w1.trans u1.symm) (w2.trans u2.symm) (w3.trans u3.symm)
    rcases hp5 with h5 | h5
    · obtain rfl := once1 hil e4 h5
      obtain ⟨rfl, -⟩ := rec_one e1 (List.getElem?_eq_getElem g1) rm
      exact .inl (own_one (List.getElem?_eq_getElem g1) (by rw [rm]; rfl) e1 hem)
    · obtain rfl := once2 hil e4 h5
      obtain ⟨rfl, -⟩ := rec_one e1 (List.getElem?_eq_getElem k1) rp
      exact .inr (own_one (List.getElem?_eq_getElem k1) (by rw [rp]; rfl) e1 hep)
  · omega

/-- **In the end the last word is 0**, as its last write leaves it. -/
theorem Marks.zero (h : W.Marks) : ∃ ep, W.H.fp ep = exw k 128 0 ∧ W.H.wv ep = .num 0 ∧ ∀ w l, l ∈ exw k 128 0 → W.LastW w l → w = ep := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨u, im, ip, em, ep, zm, zp, hlt, hem, hep, who⟩ := h
  obtain ⟨mf, mr, mw, mi, mc, mp, mv, ms⟩ := red_is hem
  obtain ⟨pf, pr, pw, pi, pc, pp, pv, ps⟩ := red_is hep
  have hne : em ≠ ep := fun h => by
    rw [h, hep] at hem
    have := (Prod.mk.inj (Event.own.inj hem).2.1).2
    omega
  have cause : W.H.Cause em ep := W.ha.base_cause (path hem hep (.inl hlt) mc pc) mp pp
  have hin : ∀ {x : W.E}, W.H.fp x = exw k 128 0 → ∀ {l}, W.H.In x l ↔ l ∈ exw k 128 0 := fun {x} hf {l} => by unfold Exec.In; rw [hf]
  have m0 : W.H.rv em = .num 0 := fresh_word W (by omega) mr mf fun w l hrf => by
    obtain ⟨q1, -, q2, q3⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rcases who ((hin mf).1 q3) q2 q1 with h | rfl | rfl
    · exact h
    · exact (W.ha.rf_self hrf mi).elim
    · exact (W.ha.not_cause_rf hrf cause).elim
  have m1' : W.H.wv em = .num downed := by rw [ms, ← mv, m0, count_down.1, Option.getD_some]
  have hlen := (exw_at W (o := 128) (e := 0) (by omega)).1
  have p0 : W.H.rv ep = .num downed := by
    rw [← m1']
    refine W.ha.rv_eq pr (fun l hl => ?_) (mf.trans pf.symm) (.inr ⟨_, 8, m1', by rw [pf]; exact exw_bits W, by rw [pf, hlen]; exact count_down.2.2⟩)
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total ep l pr hl
    obtain ⟨q1, -, q2, q3⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hl' := (hin pf).1 q3
    rcases who hl' q2 q1 with h | rfl | rfl
    · exact (W.ha.no_read_init hrf h mw ((hin mf).2 hl') mi hne cause).elim
    · exact hrf
    · exact (W.ha.rf_self hrf pi).elim
  have p1 : W.H.wv ep = .num 0 := by rw [ps, ← pv, p0, count_down.2.1, Option.getD_some]
  refine ⟨ep, pf, p1, fun w l hl hw => ?_⟩
  rcases who hl hw.2.1 hw.1 with h1 | rfl | rfl
  · exact absurd h1 (not_init_last hw pw ((hin pf).2 hl) pi)
  · exact absurd (W.ha.co_of_cause mw pw ⟨l, (hin mf).2 hl, (hin pf).2 hl⟩ hne cause) (hw.2.2 _ pw ((hin pf).2 hl))
  · rfl

variable (S : W.Stopped) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem marks_there : W.Marks := by
  -- the two additions of one thread
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 8 0 (by decide) (by decide) (by decide)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mark_tabs
  obtain ⟨s1, s2⟩ := mark_shun u1 u2 u3
  have hm : (196608 : Nat).testBit (2 * wp u + rk u) = true := by rw [u2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt u)
  have w8 : ∀ {v : Thread k}, Mate u v → 8 ≤ wp v := fun h => by rw [← h.2, u2]
  obtain ⟨im, g1, g2, g3⟩ := doer (K := 2758) S told_all_right hm s1 shuns_nil m2 m1 tog1.2.2.1 (by decide) m3 fun {v i} hv hs => by
    rcases stand_ahead a2758 (mask_ep W (w8 hv)) shuns_nil hs (fun hr h => not_open S told_all_right (by simpa using h) hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_first S told_all_right (.inr h))
  obtain ⟨ip, k1, k2, k3⟩ := doer (K := 5419) S told_all_right hm s2 shuns_nil m5 m4 (togQ.1 5419 (by simp)).1 (by decide) m6 fun {v i} hv hs => by
    rcases stand_ahead a5419 (mask_ep W (w8 hv)) shuns_nil hs (fun hr h => no_late S T h hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_5419 S T h)
  exact marks_of u1 u2 u3 g1 g2 g3 k1 k2 k3

/-- **Nobody halts at the wait for the epilogue's end.** -/
theorem no_5473 (hpc : W.pc t i = 5473) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hat⟩
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hva := (at5473 h.lt h.past hpc (.disp 4983 64 0, 8) (by rw [hpc, lines_last.2.2.2.2.2.2]; exact .head _)).1
  obtain ⟨c, x, rfl, hc⟩ := h.spin hat ((congrArg line hpc).trans mark_reds.2.2.2.2.2.2) (.inl rfl) hva (by omega) (by omega) (by omega) (by decide)
  obtain ⟨ep, pf, p1, p2⟩ := (marks_there S T).zero
  have hlen := (exw_at W (o := 128) (e := 0) (by omega)).1
  have bits := exw_bits W (o := 128) (e := 0)
  have hx : exw k 128 0 = gl k (bufA k + 128) 8 := by unfold exw; rw [Nat.mul_zero, Nat.add_zero]
  rw [hx] at pf p2 hlen bits
  exact h.number S bits (by intro h0; rw [h0] at hlen; cases hlen) pf p1 (by rw [hlen]; decide) p2 (hc 0 (by decide))
end World
end Lachesis.MegaMoe
