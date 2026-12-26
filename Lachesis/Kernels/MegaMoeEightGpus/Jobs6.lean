import Kernels.MegaMoeEightGpus.Jobs5
import Kernels.MegaMoeEightGpus.PutA
import Kernels.MegaMoeEightGpus.FarewellOpen
import Kernels.MegaMoeEightGpus.FarewellCount
import Kernels.MegaMoeEightGpus.Farewell

/-!
# The eight counters

A counter is written by its draws, and by a clearing behind the farewell; what other calls write there comes before or after. So each draw reads how many came before it, but for whole turns of 2 ^ 32. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem ctr_one {m q m' q' b b' : Nat} {two two' : Bool} (hq : q < 2) (hq' : q' < 2) (hb : b < 4) (hb' : b' < 4) (h : ctrOf m two q + b = ctrOf m' two' q' + b') : (m = 1 ↔ m' = 1) ∧ two = two' ∧ q = q' ∧ b = b' := by
  unfold ctrOf at h
  cases two <;> cases two' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> split_ifs at h <;> refine ⟨by omega, ?_, by omega, by omega⟩ <;> first | rfl | (exfalso; omega)
theorem pulls_two : ∀ d ∈ pulls, ∀ d' ∈ pulls, (d.m = 1 ↔ d'.m = 1) → d.two = d'.two → d.m = d'.m := by decide
/-- The clearing lines, and the byte that each begins at. -/
def wipes : List (Nat × Nat) := [(808, 36), (809, 28), (810, 52), (811, 44), (812, 40), (813, 32), (814, 56), (815, 48)]
theorem site_lines : ∀ x ∈ siteL, x.2.2.1 < 60 → 28 < x.2.2.2 → (∃ y ∈ wipes, y.1 = x.1) ∨ x.1 ∈ [2651, 2676] ∨ ∃ d ∈ pulls, d.p = x.1 := by decide +kernel
theorem wiper_lines : ∀ x ∈ wipes, line x.1 = (none, .st .weak (.sp .global) 4 (.disp 187 64 x.2) [.imm 0]) ∧ srcAt x.1 (.disp 187 64 x.2) (.disp (.var 1036) 64 x.2) = true := by
  intro x hx
  simp only [wipes, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by rfl, by decide +kernel⟩
theorem draw_fore : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3248, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true := tab_ok (by decide +kernel)
theorem wipe_days : ∀ q < tlen, potOk (tab [(0, 531, 0), (531, 785, 1), (785, 1088, 2), (6487, 6492, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)
theorem wipe_roles : ((List.range 303).all fun j => Nat.beq (roleAt (785 + j) / 2 ^ 8) 0) = true := by decide +kernel

theorem draw_role : ((List.range' 1109 102 ++ List.range' 2626 619).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 7 && Nat.beq r 0) = true := by decide +kernel
theorem cnt_nine {st : Nat → State} : ∀ i, cntL (barLs 9) st i = cnt st 1286 i + cnt st 2392 i + cnt st 3247 i + cnt st 5774 i + cnt st 6485 i
  | 0 => rfl
  | i + 1 => by
    have ih := cnt_nine (st := st) i
    have h : cntL (barLs 9) st (i + 1) = cntL (barLs 9) st i + if (st i).pc ∈ barLs 9 then 1 else 0 := rfl
    rw [h, ih]
    simp only [cnt, barLs, List.mem_cons, List.not_mem_nil, or_false]
    generalize (st i).pc = p
    split_ifs <;> omega

theorem own_low {o : Nat} (h1 : 28 ≤ o) (h2 : o < 60) : ¬MegaMoeEightGpus.Shared o := by unfold MegaMoeEightGpus.Shared At.token At.sharedInner At.size; omega
theorem Opened.counter (O : Opened W) {o : Nat} (h1 : 28 ≤ o) (h2 : o + 4 ≤ 60) : Stands W o 4 0 := fun b hb => by
  have := O.zeros (o + b) (by omega) (by omega) 0 (by decide)
  simpa using this

namespace World
/-- Whoever is at a scheduler's line is one of its lanes. -/
theorem draw_who {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1109 ≤ W.pc t i ∧ W.pc t i < 1211 ∨ 2626 ≤ W.pc t i ∧ W.pc t i < 3245) : wp t = 7 ∧ rk t = 0 := by
  have h1 := List.all_eq_true.1 draw_role (W.pc t i) (by rw [List.mem_append, List.mem_range'_1, List.mem_range'_1]; omega)
  have h2 := (fit hi.le hp (by omega)).2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 (wp t) (List.mem_range.2 (by have := W.set.tid t; change t.2.val / 32 < 16; omega))) (rk t) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  rw [h2] at h3
  simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] using h3
/-- And is not yet at its barrier. -/
theorem draw_early {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1109 ≤ W.pc t i ∧ W.pc t i < 1211 ∨ 2626 ≤ W.pc t i ∧ W.pc t i < 3245) : Fore W t i := by
  obtain ⟨h7, -⟩ := draw_who hi hp h
  have h1 := (W.way t).pot draw_fore hi.le (a := 0) (by change W.pc t i < _; unfold tlen; omega) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1090 by omega, show ¬W.pc t i < 1106 by omega, show ¬W.pc t i < 1107 by omega, show 1107 ≤ W.pc t i by omega, h.2]
    · simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 286 by omega, show ¬W.pc t i < 1090 by omega, show ¬W.pc t i < 1106 by omega, show ¬W.pc t i < 1211 by omega, h.1, show W.pc t i < 3248 by omega])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega), cnt_nine]
  refine ⟨by omega, ?_⟩
  simp only [barLs, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- A lane at the clearings is behind its barrier. -/
theorem aft_wipe {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : 785 ≤ W.pc t i ∧ W.pc t i < 1088) : W.Aft t i := by
  have hw : wp t < 4 := by
    have h2 := List.all_eq_true.1 wipe_roles (W.pc t i - 785) (List.mem_range.2 (by omega))
    rw [show 785 + (W.pc t i - 785) = W.pc t i by omega, Nat.beq_eq] at h2
    have h1 := role hi hp (by omega)
    by_contra hc
    have h4 : 2 ^ 8 ≤ 2 ^ (2 * wp t + rk t) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((show roleAt (W.pc t i) < 2 ^ 8 by omega).trans_le h4)] at h1; cases h1
  have := (W.way t).pot wipe_days hi.le (show W.pc t i < 6503 by omega) (a := 2) (by
    change tab _ (W.pc t i) = _
    simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 531 by omega, show ¬W.pc t i < 785 by omega, hc.1, hc.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have key : ∀ i, cntL (barLs 1) (W.st t) i = cnt (W.st t) 530 i + cnt (W.st t) 784 i + cnt (W.st t) 3278 i + cnt (W.st t) 5803 i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [barLs] at ih
      simp only [cntL, cnt, barLs, ih, List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : (W.st t i).pc = 530
      · simp [h1]; omega
      by_cases h2 : (W.st t i).pc = 784
      · simp [h2]; omega
      by_cases h3 : (W.st t i).pc = 3278
      · simp [h3]; omega
      by_cases h4 : (W.st t i).pc = 5803 <;> simp [h1, h2, h3, h4]; omega
  exact .inl ⟨hw, by rw [key]; omega⟩
/-- **A clearing stores 0**, in a word. -/
theorem wipe_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpi : W.Past t i) {x : Nat × Nat} (hx : x ∈ wipes) (hp : W.pc t i = x.1) : (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r x.2 4, .write .weak 0⟩]], []⟩ ∧ Aft W t i := by
  obtain ⟨h1, h2⟩ := wiper_lines x hx
  have hb : (808 ≤ x.1 ∧ x.1 ≤ 815) ∧ x.2 + 4 ≤ 60 ∧ x.2 % 4 = 0 := (by decide : ∀ x ∈ wipes, (808 ≤ x.1 ∧ x.1 ≤ 815) ∧ x.2 + 4 ≤ 60 ∧ x.2 % 4 = 0) x hx
  obtain ⟨ta, a1, a2⟩ := srcAt_is h2
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hbuf := buf_at hi.le hpi (by omega) (show W.pc t i < tlen by unfold tlen; omega)
  have h64 := (W.set.buf_low W.set.gpu).1
  unfold At.size at h64
  have hva : (W.st t i).val (env k t) (.disp 187 64 x.2) = some (C.buffer k.r k.r + x.2) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some ta by rw [show (W.st t i).pc = x.1 from hp]; exact a1), a2, disp_eval]
    simp only [Term.eval]; rw [hbuf]; congr 1; omega
  exact ⟨N.rec_st1 ((congrArg line hp).trans h1) hva (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) hb.2.2) (y := 0) rfl, aft_wipe hi hpi (by omega)⟩
theorem wipe_ev {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) {x : Nat × Nat} (hx : x ∈ wipes) (hp : W.pc t i = x.1) : j = 0 ∧ y = .acc ⟨bytesOf k k.r x.2 4, .write .weak 0⟩ ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ Aft W t i := by
  obtain ⟨hr, ha⟩ := wipe_rec (ev_len h) (past_of h) hx hp
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem (ev_len h)) (by rw [hr])
  exact ⟨rfl, rfl, by simp [Exec.tcgen05, h], proxy_own h (by simp), ha⟩

variable {m : Nat} {two : Bool} {q : Nat}
open Classical in
/-- **The draws of one counter**: of a loop, a matrix and a side. -/
noncomputable def drawsOf (W : World k C) (m : Nat) (two : Bool) (q : Nat) : Finset W.E :=
  W.X.fin.toFinset.filter fun e => ∃ d ∈ pulls, ∃ (t : Thread k) (i : Nat) (v : Val), W.H.ev e = .own t (t, i) 0 (addOne k (ctrOf m two q) v) ∧ d.m = m ∧ d.two = two ∧ d.side (home t) = q ∧ W.pc t i = d.p ∧ i < (W.runs t).length ∧ W.Past t i
theorem mem_draws {e : W.E} : e ∈ W.drawsOf m two q ↔ ∃ d ∈ pulls, ∃ (t : Thread k) (i : Nat) (v : Val), W.H.ev e = .own t (t, i) 0 (addOne k (ctrOf m two q) v) ∧ d.m = m ∧ d.two = two ∧ d.side (home t) = q ∧ W.pc t i = d.p ∧ i < (W.runs t).length ∧ W.Past t i := by
  simp only [drawsOf, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨d, -, t, i, v, h, -⟩ := h; exact not_init_own h, h⟩⟩
/-- What a draw is. -/
theorem draw_facts {e : W.E} (h : e ∈ W.drawsOf m two q) : W.Mine e ∧ W.H.Reads e ∧ W.H.Writes e ∧ W.H.fp e = wordAt k.r (ctrOf m two q) 4 := by
  obtain ⟨d, -, t, i, v, h, -⟩ := mem_draws.1 h
  exact ⟨⟨t, by simp [Exec.thOf, h]⟩, by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], fp_word W.set.gpu h⟩
/-- An event of a draw's record is one of its counter's. -/
theorem draw_ev {d : Pull_} (hd : d ∈ pulls) {t : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (hpc : W.pc t i = d.p) : e ∈ W.drawsOf d.m d.two (d.side (home t)) := by
  have hi := ev_len h
  have hp := past_of h
  obtain ⟨u, q', h1, -⟩ := pull_rec hd hi hp hpc
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h1])
  exact mem_draws.2 ⟨d, hd, t, i, u, h, rfl, rfl, rfl, hpc, hi, hp⟩

/-- **Who writes a counter**, of the launch: a draw, or a clearing behind the farewell. -/
theorem ctr_writer (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {e : W.E} (me : W.Mine e) (hw : W.H.Writes e) {b : Nat} (hb : b < 4) (hin : W.H.In e (buf k (ctrOf m two q + b))) :
    e ∈ W.drawsOf m two q ∨ ∃ (t : Thread k) (i : Nat), ∃ x ∈ wipes, W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r x.2 4, .write .weak 0⟩) ∧ W.pc t i = x.1 := by
  obtain ⟨c1, c2, c3⟩ := ctr_low m hm two q hq
  rcases put_site me hw W.set.gpu hin with ⟨t, i, j, a, L, x, x1, x2, -, x3, x4⟩ | ⟨-, -, h⟩
  · rcases site_lines x x1 (by omega) (by omega) with h | h | ⟨d, hd, h⟩
    · obtain ⟨y, hy, h⟩ := h
      have h1 := L.ev
      obtain ⟨rfl, h3, -⟩ := wipe_ev h1 hy (h.trans x2).symm
      rw [h3] at h1
      exact .inr ⟨t, i, y, hy, h1, (h.trans x2).symm⟩
    · exact (dead L.lt.le L.past (by rw [← x2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> rw [h] <;> decide)).elim
    · left
      have h1 := draw_ev hd L.ev (h.trans x2).symm
      have h2 := (draw_facts h1).2.2.2
      rw [Exec.In, h2] at hin
      obtain ⟨b', hb', h3⟩ := mem_word.1 hin
      have h3 : ctrOf m two q + b = ctrOf d.m d.two (d.side (home t)) + b' := by simpa [bufOf] using h3
      obtain ⟨e1, e2, e3, -⟩ := ctr_one hq (side_lt d t) hb hb' h3
      obtain ⟨d0, hd0, rfl, rfl⟩ := hx
      rw [pulls_two d0 hd0 d hd e1 e2, e2, e3]; exact h1
  · omega

/-- A clearing of a counter's byte is of its word. -/
theorem wipe_word (hm : m < 3) (hq : q < 2) {e : W.E} {t : Thread k} {i : Nat} {x : Nat × Nat} (hx : x ∈ wipes) (he : W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r x.2 4, .write .weak 0⟩)) {b : Nat} (hb : b < 4) (hin : W.H.In e (buf k (ctrOf m two q + b))) : x.2 = ctrOf m two q := by
  rw [Exec.In, fp_word W.set.gpu he] at hin
  obtain ⟨b', hb', h3⟩ := mem_word.1 hin
  have h3 : ctrOf m two q + b = x.2 + b' := by simpa [bufOf] using h3
  have h4 : x.2 % 4 = 0 := (by decide : ∀ x ∈ wipes, x.2 % 4 = 0) x hx
  have := (ctr_low m hm two q hq).2.2
  omega
/-- What a draw does is before whatever a clearing does. -/
theorem draw_before (U : W.X.Each Uses) (B : Begins W) {a e : W.E} (h : a ∈ W.drawsOf m two q) {t : Thread k} {i : Nat} {x : Nat × Nat} (hx : x ∈ wipes) (he : W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r x.2 4, .write .weak 0⟩)) (hp : W.pc t i = x.1) : W.H.BasePath a e := by
  obtain ⟨d, hd, u, i', v, h1, -, -, -, h2, h3, h4⟩ := mem_draws.1 h
  obtain ⟨-, -, c2, -, ha⟩ := wipe_ev he hx hp
  have hl := (pulls_low d hd).2
  exact grid_cross U B h1 he (draw_early h3 h4 (by omega)) ha (by simp [Exec.tcgen05, h1]) c2
theorem launch_same {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {x : Ev Loc} (h : W.H.ev e = .own t r j x) : W.H.launchAt e = k.κ.val := by
  have h2 : W.H.launchAt e = W.H.launchOf (k.th t) := by unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf; rw [h, show W.H.thOf e = some (k.th t) by simp [Exec.thOf, h]]
  exact h2.trans (W.X.launch (k.th t))
/-- Two uses of a word at the kernel's own scope or wider are strong to each other. -/
theorem strong_two {a b : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu ∨ x.scope? = some .sys) (hy : y.scope? = some .gpu ∨ y.scope? = some .sys) : W.H.MorallyStrong a b := by
  have dev : W.H.deviceOf a = W.H.deviceOf b := by unfold Exec.deviceOf; rw [launch_same ha, launch_same hb]
  refine MorallyStrong.of_acc ha hb (.inr ⟨?_, ?_⟩) (by rintro v rfl; rcases hx with h | h <;> cases h) (by rintro v rfl; rcases hy with h | h <;> cases h)
  · rcases hx with hx | hx <;> simp [ScopeIncludes, Exec.scope?, Exec.acc?, ha, hx, dev]
  · rcases hy with hy | hy <;> simp [ScopeIncludes, Exec.scope?, Exec.acc?, hb, hy, dev]

/-- **A counter is counted.** -/
theorem ctr_counted (U : W.X.Each Uses) (B : Begins W) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) : W.H.CountedOver (wordAt k.r (ctrOf m two q) 4) (W.drawsOf m two q) where
  ne := word_ne (by decide)
  writes w l hw hl hin := by
    obtain ⟨c1, c2, -⟩ := ctr_low m hm two q hq
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have inA : ∀ a ∈ W.drawsOf m two q, W.Mine a ∧ W.H.Writes a ∧ W.H.In a (buf k (ctrOf m two q + b)) := fun a ha => by
      obtain ⟨h1, -, h2, h3⟩ := draw_facts ha
      exact ⟨h1, h2, by rw [Exec.In, h3]; exact mem_word.2 ⟨b, hb, rfl⟩⟩
    by_cases hmi : W.Mine w
    · rcases ctr_writer hm hq hx hmi hw hb hin with h | ⟨t, i, x, hx', h1, h2⟩
      · exact .inr (.inl h)
      · refine .inr (.inr fun a ha => ?_)
        obtain ⟨g1, g2, g3⟩ := inA a ha
        have hC := draw_before U B ha hx' h1 h2
        obtain ⟨d, hd, u, i', v, k1, -, -, -, k2, -⟩ := mem_draws.1 ha
        refine W.ha.co_of_cause g2 hw ⟨_, g3, hin⟩ (fun e => ?_) (W.ha.base_cause hC (proxy_own k1 (by simp)) (wipe_ev h1 hx' h2).2.2.2.1 (by rw [wipe_word hm hq hx' h1 hb hin] at h1; simp [Exec.address, k1, h1, Ev.fp]))
        subst e
        have := (draw_facts ha).2.1
        simp [Exec.Reads, Exec.acc?, h1, Op.reads, Op.mapR] at this
    · rcases other_write U (own_low (by omega) (by omega)) hw hin hmi with h | h
      · exact .inl fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2
      · exact .inr (.inr fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2)
  rmw a ha := by
    obtain ⟨h1, h2, h3, h4⟩ := draw_facts ha
    obtain ⟨d, hd, u, i', v, k1, -⟩ := mem_draws.1 ha
    exact ⟨h2, h3, h4, not_init_own k1⟩
  atomic a ha b hb := by
    obtain ⟨d, hd, u, i', v, k1, -⟩ := mem_draws.1 ha
    obtain ⟨d', hd', u', i'', v', k1', -⟩ := mem_draws.1 hb
    exact (strong_two k1 k1' (.inl rfl) (.inl rfl)).atomic
  uniform := ⟨8, fun l hl => Run.space_word l hl⟩

open Classical in
/-- How many draws came before one. -/
noncomputable def rank_ (W : World k C) (m : Nat) (two : Bool) (q : Nat) (e : W.E) : Nat := ((W.drawsOf m two q).filter (W.H.co · e)).card
open Classical in
/-- **A draw reads how many came before it**, as 32 bits have it. -/
theorem draw_reads (U : W.X.Each Uses) (O : Opened W) (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {e : W.E} (he : e ∈ W.drawsOf m two q) : W.H.rv e = .num (W.rank_ m two q e % 2 ^ 32) := by
  have hc := ctr_counted U O.begins hm hq hx
  obtain ⟨c1, c2, -⟩ := ctr_low m hm two q hq
  have wid : ((wordAt k.r (ctrOf m two q) 4).map fun l => (W.H.space l).bits).sum = 32 := by
    rw [width_sum (k := 8) fun l hl => Run.space_word l hl, word_length]
  have all := CountedOver.count W.ha hc (P := fun S v => v = .num (S.card % 2 ^ 32)) (fun S v h => ⟨_, h, by rw [wid]; exact Nat.mod_lt _ (by decide)⟩) (fun a ha h0 => ?_) (fun a ha h2 => ?_)
  · have := all e he; unfold rank_; convert this
  · obtain ⟨h1, h2, h3, h4⟩ := draw_facts ha
    rw [stands_value U (O.counter c1 c2) (fun b hb => own_low (by omega) (by omega)) h1 h2 h4 fun w l hrf hmi => ?_]
    · rfl
    · obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
      rw [Exec.In, h4] at g4
      obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
      rcases ctr_writer hm hq hx hmi g1 hb g3 with h | ⟨t, i, x, hx', k1, k2⟩
      · exact h0 _ _ hrf h
      · -- a clearing comes after
        obtain ⟨d, hd, u, i', v, k3, -⟩ := mem_draws.1 ha
        exact W.ha.not_cause_rf hrf (W.ha.base_cause (draw_before U O.begins ha hx' k1 k2) (proxy_own k3 (by simp)) (wipe_ev k1 hx' k2).2.2.2.1 (by rw [wipe_word hm hq hx' k1 hb g3] at k1; simp [Exec.address, k3, k1, Ev.fp]))
  · obtain ⟨d, hd, u, i', v, k1, -⟩ := mem_draws.1 ha
    obtain rfl : v = _ := by simpa [Exec.rv, Exec.acc?, k1, Op.rv?, Op.mapR] using h2
    have ni : a ∉ (W.drawsOf m two q).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    rw [Finset.card_insert_of_notMem ni]
    simp only [Exec.wv, Exec.acc?, k1, Op.mapR, Upd.eval]
    generalize ((W.drawsOf m two q).filter (W.H.co · a)).card = n
    change Val.num ((n % 2 ^ 32 % 2 ^ (8 * 4) + 1) % 2 ^ 32 % 2 ^ (8 * 4)) = _
    congr 1; omega
end World
end Lachesis.MegaMoeEightGpus
