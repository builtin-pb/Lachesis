import Kernels.MegaMoeEightGpus.FarewellLone
import Kernels.MegaMoeEightGpus.OutAddr

/-! # What one kernel shows of itself for the ranks' words: what comes before what -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem bar1_tab : ∀ q < tlen, potOk (tab [(0, 286, 0), (286, 531, 0), (531, 785, 1), (785, 1088, 2), (6487, 6492, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)

namespace World
/-- The phase of barrier 1 that a line of warps 0 to 3 lies in. -/
theorem phase1 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 286 ≤ W.pc t i ∧ W.pc t i < 1088) : cntL (barLs 1) (W.st t) i = if W.pc t i < 531 then 0 else if W.pc t i < 785 then 1 else 2 := by
  have key : ∀ {a : Int}, tab [(0, 286, 0), (286, 531, 0), (531, 785, 1), (785, 1088, 2), (6487, 6492, 1)] (W.pc t i) = some a → (cntL (barLs 1) (W.st t) i : Int) = a := fun {a} h1 => by
    have h1 := (W.way t).pot bar1_tab hi.le (a := a) (by change W.pc t i < _; unfold tlen; omega) h1
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    rw [cntL1]; push_cast; omega
  have h2 : tab [(0, 286, 0), (286, 531, 0), (531, 785, 1), (785, 1088, 2), (6487, 6492, 1)] (W.pc t i) = some ((if W.pc t i < 531 then 0 else if W.pc t i < 785 then 1 else 2 : Nat) : Int) := by
    generalize W.pc t i = q at h
    simp only [tab, ble_dec, blt_dec, show ¬q < 286 by omega, show 286 ≤ q by omega, decide_true, decide_false, Bool.and_false, Bool.cond_false, Bool.true_and]
    by_cases h1 : q < 531
    · simp [h1]
    · by_cases h2 : q < 785
      · simp [h1, h2, show 531 ≤ q by omega]
      · simp [h1, h2, show 785 ≤ q by omega, h.2]
  exact_mod_cast key h2

/-! ## The waits at the sums -/

/-- What a thread reads at a line that polls. -/
theorem spin_fp {a : W.E} {t : Thread k} {i j q o w : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) {sm : Strength Rd} {x p : Nat} {c : Src Nat} {body : LoopBody Nat} {pos : Bool} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x c body p pos))
    (ha : (W.st t i).val (env k t) c = some (C.buffer k.r q + o)) (hq : q < 8) (ho : o + w ≤ At.size) (h0 : 0 < w) (hw : w ∣ 128) (hm : o % w = 0) : b.fp = bytesOf k q o w := by
  have hr := List.getElem?_eq_getElem (in_run h)
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨_, n, _, e1, h2, h3⟩ := own_pos h
  cases e1
  rw [hr] at h2; cases h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨v, h6, ls, h7, _, -, _, -, hv, -⟩ := hv
  rw [ha] at h6; cases h6
  rw [W.set.bytes_buf t hq ho h0 hw hm] at h7; cases h7
  rw [← hv] at h4
  have h4 := List.mem_of_getElem? h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  have h5 := List.mem_of_getElem? h5
  rcases h4 with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at h5 <;> rw [h5]

theorem _root_.Lachesis.MegaMoeEightGpus.spin_lines : (∃ x y z, line 588 = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 x (.disp 436 64 0) y z true)) ∧ (∃ x y z, line 981 = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 x (.disp 728 64 0) y z true)) ∧ (∃ x y z, line 5857 = (none, .spin (.strong .acquire .sys) (.sp .global) 8 x (.disp 5204 64 0) y z true)) ∧
    rd (bankAt 588) (.disp 436 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 106400) (.lit 3)) (.unary .mov (.var 2))) (.lit 8))) (.lit 17152)) 64 0) ∧
    rd (bankAt 981) (.disp 728 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.and 32) (.binary (.add 32) (.binary (.add 32) (.var 284) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2))) (.lit 4294967292)) (.lit 511)) (.lit 8))) (.lit 17152)) 64 0) ∧
    domOk 571 [(572, 589)] = true ∧ line 571 = (some (423, true), .bra 782) ∧ look (bankAt 571) 423 = some (.binary (.setp .gt 32 false) (.var 106400) (.lit 47)) ∧ headOfVar 106400 = some 570 := by
  refine ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ?_⟩; decide +kernel
theorem _root_.Lachesis.MegaMoeEightGpus.count_addr {b m : Nat} (h : b + At.size ≤ 2 ^ 64) (hm : m < 512) : (((b + m % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 17152) % 2 ^ 64 + 0) % 2 ^ 64 = b + (17152 + 8 * m) := by unfold At.size at h; omega

/-- **The counts' readers** (588, 981) read below the sums, whatever they were told. -/
theorem count_reads {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 588 ∨ W.pc t i = 981) : ∃ m < 512, ∃ c x y z, line (W.pc t i) = (none, .spin (.strong .relaxed .sys) (.sp .global) 8 x c y z true) ∧ (W.st t i).val (env k t) c = some (C.buffer k.r k.r + (17152 + 8 * m)) := by
  obtain ⟨⟨x, y, z, l1⟩, ⟨x', y', z', l2⟩, -, t1, t2, d, b1, b2, v1⟩ := spin_lines
  have N := W.nx (List.getElem?_eq_getElem hi)
  have T := W.way t
  have hb := (W.set.buf_low W.set.gpu).1
  have hB := buf_at hi.le hp (by omega) (by unfold tlen; omega)
  rcases h with h | h
  · have h47 : W.ρ t i 106400 % 2 ^ 32 ≤ 47 := by
      obtain ⟨j, h1, h2, h3⟩ := T.since_dom d hi.le (by rw [show (W.st t i).pc = 588 from h]; decide) (by rw [show (W.st t i).pc = 588 from h]; decide)
      have hj : j < (W.runs t).length := by omega
      have c := (took_br hj h2 b1 b2).2 (fun h4 => by have h5 := h3 (j + 1) (by omega) h1; rw [show (W.st t (j + 1)).pc = _ from h4] at h5; cases h5)
      rw [T.same v1 (by decide) h1.le hi.le fun m h4 h5 h6 => by have h7 := h3 m h4 h5; rw [h6] at h7; cases h7]
      simp only [Term.eval, op_gt] at c
      by_contra h0
      rw [ite_eq_left (by omega)] at c; cases c
    have hln := ln_lt t
    refine ⟨8 * (W.ρ t i 106400 % 2 ^ 32) + ln t, by omega, _, _, _, _, (congrArg line h).trans l1, ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 588 from h]; exact t1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_mov, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), ln_num hi.le, hB]
    rw [show (W.ρ t i 106400 * 2 ^ 3 % 2 ^ 32 + ln t) % 2 ^ 32 = 8 * (W.ρ t i 106400 % 2 ^ 32) + ln t by omega]
    exact congrArg some (count_addr hb (by omega))
  · refine ⟨((W.ρ t i 284 + W.ρ t i 3 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + 4294967292) % 2 ^ 32 &&& 511, lt_of_le_of_lt Nat.and_le_right (by decide), _, _, _, _, (congrArg line h).trans l2, ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 981 from h]; exact t2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_mov, op_wide32, op_and, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hB]
    generalize hg : (((W.ρ t i 284 + W.ρ t i 3 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 + 4294967292) % 2 ^ 32 &&& 511) = g
    have : g < 512 := hg ▸ lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [Nat.mod_eq_of_lt (show g < 2 ^ 32 by omega)]
    exact congrArg some (count_addr hb this)

/-- **A wait at an expert's sum has seen all eight ranks announce.** -/
theorem poll_seen {P : PollAt} (hP : P ∈ pollsT) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = P.p) : ∃ (h48 : P.off + ln t < 48) (p : W.E) (y : Ev Loc), W.H.ev p = .own t (t, i) 1 y ∧ HasWaited y ∧ W.X.ranks.poll k.j W.me ⟨P.off + ln t, h48⟩ p := by
  obtain ⟨h48, c, u0, u1, pk, hr, ⟨b, q, rfl⟩, he, -⟩ := at_poll hP hi (hp.mono (Nat.le_succ i)) hpc
  obtain ⟨p, h1⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [hr]; rfl) : ownAt W.X.all t i 1 0 = some (.acc ⟨bytesOf k k.r (At.sum (P.off + ln t)) 8, .read (.strong .acquire .sys) (.wait (.exits b q true)) u1⟩))
  have ans : (Cond.exits b q true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers h1 rfl
  obtain ⟨m, rfl⟩ : ∃ m, u1 = .num m := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  have hf : W.H.fp p = wordAt k.r (At.sum (P.off + ln t)) 8 := fp_word W.set.gpu h1
  have hm : m < 2 ^ 64 := by
    have hrv : W.H.rv p = .num m := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Option.bind]
    have := W.ha.rv_num_lt (by simp [Exec.Reads, Exec.acc?, h1, Op.reads]) hrv
    rwa [hf, width_sum (k := 8) fun l hl => Run.space_word l hl, word_length] at this
  rw [he m hm] at ans
  exact ⟨h48, p, _, h1, ⟨_, _, _, _, rfl⟩, act_of h1 (by simp [Exec.tcgen05, h1]), m, ⟨_, _, _, _, _, h1, by simp, hf⟩, of_decide_eq_true (Option.some.inj ans)⟩

/-- **Who reads eight bytes for other ranks to see**: a wait at a sum, a wait at a count, the wait at the words for the results. -/
theorem looks_is (Kn : Experts W) {q o : Nat} {p : W.E} (h1 : W.X.Act k.j W.me p) (h2 : W.H.Looks .sys (wordAt q o 8) p) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev p = .own t (t, i) j (.acc b) ∧ W.H.tcgen05 p = false ∧
    ((∃ P ∈ pollsT, W.pc t i = P.p ∧ o = At.sum (P.off + ln t)) ∨ (∃ m < 512, o = 17152 + 8 * m) ∨ W.pc t i = 5857 ∧ ∃ r < 8, o = 128 + 8 * r) := by
  obtain ⟨_, _, _, fp, d, u, v, h2, h3⟩ := h2
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act h1
  rw [show W.X.H.ev p = _ from h4] at h2
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h2
  cases h9
  have hl : W.H.In p (none, .heap q o) := by unfold Exec.In; rw [h3]; exact mem_word.2 ⟨0, by decide, by rw [Nat.add_zero]⟩
  have hlen : fp.length = 8 := by
    have := congrArg List.length ((fp_acc h4).symm.trans h3)
    rwa [List.length_map, word_length] at this
  have hi := in_run h4
  have hp := past_of h4
  have fin : ∀ P ∈ pollsT, W.pc t i = P.p → ∃ P ∈ pollsT, W.pc t i = P.p ∧ o = At.sum (P.off + ln t) := fun P hP hpc => by
    refine ⟨P, hP, hpc, ?_⟩
    obtain ⟨-, c, u0, u1, pk, hr, -⟩ := at_poll hP hi hp hpc
    have hf : W.H.fp p = wordAt k.r (At.sum (P.off + ln t)) 8 := by
      rcases duo_ev h4 hi hr with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at h4 <;> exact fp_word W.set.gpu h4
    exact (word_inj (hf.symm.trans h3) (by decide) (by decide)).2.symm
  have low : W.pc t i = 588 ∨ W.pc t i = 981 → ∃ m < 512, o = 17152 + 8 * m := fun h6 => by
    obtain ⟨m, hm, c, x, y, z, hl', ha⟩ := count_reads hi hp h6
    have := spin_fp h4 hl' ha W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
    dsimp only at this
    subst this
    exact ⟨m, hm, (word_inj ((fp_word W.set.gpu h4).symm.trans h3) (by decide) (by decide)).2.symm⟩
  refine ⟨t, i, j, _, h4, h5, ?_⟩
  rcases sys_line h4 (.inl (by simp [Exec.Reads, Exec.acc?, h4, Op.reads])) hl rfl with ⟨-, h6⟩ | ⟨h6, -⟩
  swap
  · rw [show fp.length = 4 from h6] at hlen; cases hlen
  simp only [reads8, List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with h6 | h6 | h6 | h6 | h6 | h6 | h6
  · exact .inl (fin _ (.head _) h6)
  · exact .inl (fin _ (.tail _ (.head _)) h6)
  · exact .inr (.inl (low (.inl h6)))
  · exact .inr (.inl (low (.inr h6)))
  · exact .inl (fin _ (.tail _ (.tail _ (.head _))) h6)
  · exact .inl (fin _ (.tail _ (.tail _ (.tail _ (.head _)))) h6)
  · obtain ⟨-, -, ⟨x, y, z, l⟩, -⟩ := spin_lines
    obtain ⟨r, hr, ha⟩ := fetch_at Kn hi hp h6
    have := spin_fp h4 ((congrArg line h6).trans l) (o := 128 + 8 * r) (by rw [ha, Nat.add_assoc]) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
    dsimp only at this
    subst this
    exact .inr (.inr ⟨h6, r, hr, (word_inj ((fp_word W.set.gpu h4).symm.trans h3) (by decide) (by decide)).2.symm⟩)

/-- Who reads an expert's sum. -/
theorem poll_is (Kn : Experts W) {e : Fin 48} {p : W.E} (h : W.X.ranks.poll k.j W.me e p ∨ W.X.ranks.look k.j W.me (.total W.me e) p) : W.X.Act k.j W.me p ∧ W.H.fp p = wordAt k.r (At.sum e) 8 ∧ ∃ P ∈ pollsT, ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev p = .own t (t, i) j (.acc b) ∧ W.pc t i = P.p ∧ W.H.tcgen05 p = false := by
  obtain ⟨h1, h2⟩ : W.X.Act k.j W.me p ∧ W.H.Looks .sys (wordAt k.r (At.sum e) 8) p := by
    rcases h with h | h
    · obtain ⟨h1, n, h2, -⟩ := h; exact ⟨h1, h2.looks⟩
    · exact h
  have he := e.isLt
  have ho : At.sum e = 33536 + 8 * e := rfl
  obtain ⟨t, i, j, b, h4, h5, ⟨P, hP, h6, -⟩ | ⟨m, hm, h6⟩ | ⟨-, r, hr, h6⟩⟩ := looks_is Kn h1 h2
  · obtain ⟨_, _, _, _, _, _, _, -, h3⟩ := h2
    exact ⟨h1, h3, P, hP, t, i, j, b, h4, h6, h5⟩
  · omega
  · omega

/-! ## Where a thread has been -/

/-- Before a line whose block is entered from two lines a thread was at one of them. -/
theorem entered {t : Thread k} {i p q a b : Nat} (hi : i ≤ (W.runs t).length) (h : W.pc t i = p) (hp : p < tlen) (h1 : headOf p ≤ q) (h2 : q < p) (h0 : q ≠ 0) (hc : (cutOf q).isSome) (he : predT q = [a, b]) :
    ∃ m < i, W.pc t (m + 1) = q ∧ (W.pc t m = a ∨ W.pc t m = b) := by
  have T := W.way t
  obtain ⟨-, a2, -⟩ := T.at_ hi h (hp.trans (by decide)) h1 h2
  obtain ⟨m, hm⟩ : ∃ m, i - (p - q) = m + 1 := by
    cases h : i - (p - q) with
    | zero => rw [h] at a2; have h3 := T.pc0; have := T.code.cases; unfold tlen at hp; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at a2
  have h6 := came_from W (j := m) (by omega) a2 (by omega) h0 hc
  rw [he] at h6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
  exact ⟨m, by omega, a2, h6⟩

theorem _root_.Lachesis.MegaMoeEightGpus.poll_enter : (predT 514 = [508, 513] ∧ predT 493 = [487, 492] ∧ predT 3274 = [3268, 3273] ∧ predT 5800 = [5788, 5799]) ∧ (headOf 530 = 514 ∧ headOf 508 = 493 ∧ headOf 513 = 493 ∧ headOf 492 = 485 ∧ headOf 3278 = 3274 ∧ headOf 5803 = 5800) ∧ ((cutOf 514).isSome ∧ (cutOf 493).isSome ∧ (cutOf 3274).isSome ∧ (cutOf 5800).isSome) ∧
    line 487 = (some (350, true), .bra 493) ∧ look (bankAt 487) 350 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 47)) ∧ line 508 = (some (371, true), .bra 514) ∧ look (bankAt 508) 371 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.unary .mov (.var 2)) (.lit 32)) (.lit 47)) := by decide +kernel
theorem _root_.Lachesis.MegaMoeEightGpus.first_role : ∀ p ∈ [3278, 5803], ∀ r < 2, (roleAt p).testBit (2 * 0 + r) = false := by decide +kernel

/-- The lane for expert `e` has waited at its sum when the block's first warp comes to 530. -/
theorem polled530 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : W.pc t i = 530) (e : Nat) (he : e < 48) (hl : ln t = e % 32) : ∃ P ∈ pollsT, P.off + ln t = e ∧ ∃ m < i, W.pc t m = P.p := by
  obtain ⟨⟨e1, e2, -⟩, ⟨d1, d2, d3, d4, -⟩, ⟨c1, c2, -⟩, l1, l2, l3, l4⟩ := poll_enter
  have hln := ln_lt t
  obtain ⟨m, hm, a1, a2⟩ := entered hi h (by decide) (d1.trans_le (by decide)) (by decide) (by decide) c1 e1
  by_cases h32 : e < 32
  · obtain ⟨m', hm', b1, b2⟩ : ∃ m' < m, W.pc t (m' + 1) = 493 ∧ (W.pc t m' = 487 ∨ W.pc t m' = 492) := by
      rcases a2 with a2 | a2
      · exact entered (by omega) a2 (by decide) (d2.trans_le (by decide)) (by decide) (by decide) c2 e2
      · exact entered (by omega) a2 (by decide) (d3.trans_le (by decide)) (by decide) (by decide) c2 e2
    have b2 := b2.resolve_left fun h' => by
      have := (took_br (by omega) h' l1 l2).1 (by rw [b1]; decide)
      simp only [Term.eval, op_gt, op_mov, ln_num (show m' ≤ (W.runs t).length by omega)] at this
      rw [ite_eq_right (by omega)] at this; exact this rfl
    obtain ⟨-, b3, -⟩ := (W.way t).at_ (q := 491) (by omega) b2 (by decide) (d4.trans_le (by decide)) (by decide)
    exact ⟨_, .head _, by change 0 + ln t = e; omega, m' - (492 - 491), by omega, b3⟩
  · have a2 := a2.resolve_left fun h' => by
      have := (took_br (by omega) h' l3 l4).1 (by rw [a1]; decide)
      simp only [Term.eval, op_gt, op_mov, op_add, ln_num (show m ≤ (W.runs t).length by omega)] at this
      rw [ite_eq_right (by omega)] at this; exact this rfl
    obtain ⟨-, b3, -⟩ := (W.way t).at_ (q := 512) (by omega) a2 (by decide) (d3.trans_le (by decide)) (by decide)
    exact ⟨_, .tail _ (.head _), by change 32 + ln t = e; omega, m - (513 - 512), by omega, b3⟩

/-- **Whoever is behind a meeting at barrier 1 has waited for all announcements to its rank.** -/
theorem polled_first {x : W.E} {t : Thread k} {i j n : Nat} {y : Ev Loc} (h : W.H.ev x = .own t (t, i) j y) (hw : wp t ∈ barW 1) (hn : cntL (barLs 1) (W.st t) i = n + 1) (c : W.H.tcgen05 x = false) (e : Fin 48) : ∃ p, W.X.ranks.poll k.j W.me e p ∧ W.H.HeldBy p x := by
  obtain ⟨u, hc, hz, hl⟩ := W.thread t.1.val 0 (e.val % 32) (W.set.cta t) (by decide) (by omega)
  have z1 : wp u ∈ barW 1 := by rw [hz]; decide
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h hw hn
  obtain ⟨iu, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 0) (by omega) hc z1
  have g4 : cntL (barLs 1) (W.st u) iu = 0 := g4
  have h5 : W.pc u iu = 530 := by
    have g3 : W.pc u iu = 530 ∨ W.pc u iu = 784 ∨ W.pc u iu = 3278 ∨ W.pc u iu = 5803 := by simpa [barLs] using g3
    have no : ∀ p ∈ [3278, 5803], W.pc u iu ≠ p := fun p hp h => by
      have := role g1 g2 (by rw [h]; exact (by decide : ∀ p ∈ [3278, 5803], 24 ≤ p ∧ p < 6503) p hp)
      rw [h, hz, first_role p hp _ (rk_lt u)] at this; cases this
    rcases g3 with h | h | h | h
    · exact h
    · have := phase1 g1 (by rw [h]; decide)
      rw [h, g4] at this; cases this
    · exact absurd h (no _ (by decide))
    · exact absurd h (no _ (by decide))
  obtain ⟨P, hP, a1, m, a2, a3⟩ := polled530 g1.le h5 e e.isLt hl
  obtain ⟨h48, p, y', b1, b2, b3⟩ := poll_seen hP (by omega) (g2.mono (by omega)) a3
  refine ⟨p, by convert b3 using 2; exact a1.symm, (bar_ahead (b := 1) b1 h hc z1 hw ?_ ?_ (by obtain ⟨_, _, _, _, rfl⟩ := b2; simp [Exec.tcgen05, b1]) c).imp (·.1) (· b2)⟩
  · change W.pc u m ∉ barLs 1
    rw [a3]; exact (by decide : ∀ P ∈ pollsT, P.p ∉ barLs 1) P hP
  · have := cntL_mono (L := barLs 1) (st := W.st u) a2.le
    change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega

theorem low_warp {t : Thread k} (h : t.2.val < 8) : wp t = 0 ∧ ln t = t.2.val := by unfold wp ln; omega

section
variable (U : W.X.Each Uses) (B : Begins W)
include U B
/-- **Before a rank's 5799 and 1072 comes the first block's wait at an expert's sum.** -/
theorem lone_begun {d : Fin 8} {b : W.E} (h : W.X.ranks.done k.j W.me d b ∨ W.X.ranks.leave k.j W.me d b) : ∃ e p, W.X.ranks.poll k.j W.me e p ∧ W.H.HeldBy p b := by
  refine ⟨0, ?_⟩
  rcases h with h | h
  · obtain ⟨t, i, j, _, h1, h2, h3, h4 | h4⟩ := back_is d.isLt W.set.gpu h.1 h.2.1
    · exact absurd h4.2.1 (by decide)
    obtain ⟨-, -, -, _, hr⟩ := at5799 (in_run h1) (past_of h1) h4.1
    have h5 := sole_rec h1 hr
    have := (W.way t).pot Epi.lastT1 (in_run h1).le (a := 1) (by rw [show (W.st t i).pc = _ from h4.1]; decide) (by rw [show (W.st t i).pc = _ from h4.1]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    exact polled_first h5 (by rw [h3]; decide) (n := 0) (by rw [cntL1]; omega) (by simp [Exec.tcgen05, h5]) 0
  · obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := leave_is U B h
    obtain ⟨-, h8, _, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
    have h5 := sole_rec h1 hr
    have := phase1 (in_run h1) (by rw [h2]; decide)
    exact polled_first h5 (by rw [(low_warp h8).1]; decide) (n := 1) (by rw [this, h2]; rfl) (by simp [Exec.tcgen05, h5]) 0
end

/-! ## What the first block's epilogue has done -/

/-- The meetings of warp 8 at barrier 1. -/
theorem ep_phase {t : Thread k} (hw : wp t = 8) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 1) : W.pc t i = 3278 ∧ cntL (barLs 1) (W.st t) i = 0 ∨ W.pc t i = 5803 ∧ cntL (barLs 1) (W.st t) i = 1 := by
  have g3 : W.pc t i = 530 ∨ W.pc t i = 784 ∨ W.pc t i = 3278 ∨ W.pc t i = 5803 := by simpa [barLs] using h
  have no : ∀ p ∈ [530, 784], W.pc t i ≠ p := fun p hp' h => by
    have := role hi hp (by rw [h]; exact (by decide : ∀ p ∈ [530, 784], 24 ≤ p ∧ p < 6503) p hp')
    rw [h, hw, not_ep p hp' _ (rk_lt t)] at this; cases this
  have k1 := fun {a} => (W.way t).pot Epi.lastT1 hi.le (a := a) (by change W.pc t i < _; unfold tlen; omega)
  rw [cntL1]
  rcases g3 with h | h | h | h
  · exact absurd h (no _ (by decide))
  · exact absurd h (no _ (by decide))
  · have := k1 (a := 0) (by rw [show (W.st t i).pc = _ from h]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; exact .inl ⟨h, by omega⟩
  · have := k1 (a := 1) (by rw [show (W.st t i).pc = _ from h]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; exact .inr ⟨h, by omega⟩

/-- Block 0's lane `l` of warp 8 is one that adds. -/
theorem adder {t : Thread k} (h0 : t.1.val = 0) (hw : wp t = 8) (hl : ln t < 8) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 3268 ∨ W.pc t i = 5788) : noneOf.eval (W.ρ t i) = 0 := by
  have h1 := (wp_num hi.le hp (by omega)).1
  simp only [noneOf, x3273, Term.eval, op_mov, (tid_num hi.le).2, h0, ln_num hi.le, h1, hw]
  rw [show AluOp.apply (.add 32) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [8, 4294967288], 5], ln t] = ln t by simp only [op_add, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide)]; omega]
  have : ∀ l < 8, AluOp.apply (.not 1) [AluOp.apply (.and 1) [AluOp.apply (.setp .eq 32 false) [0, 0], AluOp.apply (.setp .lt 32 false) [l, 8]]] = 0 := by decide
  exact this _ hl

/-- **Behind a meeting of the first block's at barrier 1 it owes every rank.** -/
theorem owes_there {x : W.E} {t : Thread k} {i j n : Nat} {y : Ev Loc} (h : W.H.ev x = .own t (t, i) j y) (h0 : t.1.val = 0) (hw : wp t ∈ barW 1) (hn : cntL (barLs 1) (W.st t) i = n + 1) (s : Fin 8) : ∃ a, W.X.ranks.owes k.j W.me s a := by
  obtain ⟨u, hc, hz, hl⟩ := W.thread 0 8 s.val (by decide) (by decide) (by omega)
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h hw hn
  obtain ⟨iu, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 0) (by omega) (hc.trans h0.symm) (by rw [hz]; decide)
  obtain ⟨h5, -⟩ := (ep_phase hz g1 g2 g3).resolve_right fun h => by have := h.2.symm.trans g4; cases this
  obtain ⟨⟨-, -, e1, -⟩, ⟨-, -, -, -, d1, -⟩, ⟨-, -, c1, -⟩, -⟩ := poll_enter
  obtain ⟨l1, l2, -⟩ := back_who
  obtain ⟨m, hm, a1, a2⟩ := entered g1.le h5 (by decide) (d1.trans_le (by decide)) (by decide) (by decide) c1 e1
  have a2 := a2.resolve_left fun h' => (took_br (by omega) h' l1 l2).1 (by rw [a1]; decide) (adder hc hz (by omega) (by omega) (g2.mono hm.le) (.inl h'))
  obtain ⟨-, -, -, _, hr⟩ := at3273 (by omega) (g2.mono hm.le) a2
  obtain ⟨a, ha⟩ := there1 (by omega) (g2.mono hm) hr
  obtain ⟨h8, h9⟩ := owes_at ha a2
  exact ⟨a, by convert h9 using 2; exact hl.symm⟩

section
variable (U : W.X.Each Uses) (B : Begins W)
include U B
theorem lone_opened {d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) (s : Fin 8) : ∃ b, W.X.ranks.owes k.j W.me s b := by
  obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := leave_is U B h
  have h8 : t.2.val < 8 := by omega
  have := phase1 (in_run h1) (by rw [h2]; decide)
  exact owes_there h1 h3 (by rw [(low_warp h8).1]; decide) (n := 1) (by rw [this, h2]; rfl) s

/-- **A kernel signals its leave after it has told all ranks that their products are there.** -/
theorem finished {d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) (d' : Fin 8) : ∃ b, W.X.ranks.done k.j W.me d' b ∧ W.H.Ahead b a := by
  obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := leave_is U B h
  obtain ⟨-, h8, _, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
  have h1 := sole_rec h1 hr
  have h6 : cntL (barLs 1) (W.st t) i = 2 := (phase1 (in_run h1) (by rw [h2]; decide)).trans (by rw [h2]; rfl)
  have hw : wp t ∈ barW 1 := by rw [(low_warp h8).1]; decide
  obtain ⟨u, hc, hz, hl⟩ := W.thread 0 8 d'.val (by decide) (by decide) (by omega)
  have z1 : wp u ∈ barW 1 := by rw [hz]; decide
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h1 hw (n := 1) h6
  obtain ⟨iu, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 1) (by omega) (hc.trans h3.symm) z1
  obtain ⟨h5, -⟩ := (ep_phase hz g1 g2 g3).resolve_left fun h => by have := h.2.symm.trans g4; cases this
  obtain ⟨⟨-, -, -, e1⟩, ⟨-, -, -, -, -, d1⟩, ⟨-, -, -, c1⟩, -⟩ := poll_enter
  obtain ⟨-, -, -, l1, l2, -⟩ := back_who
  obtain ⟨m, hm, a1, a2⟩ := entered g1.le h5 (by decide) (d1.trans_le (by decide)) (by decide) (by decide) c1 e1
  have a2 := a2.resolve_left fun h' => (took_br (by omega) h' l1 l2).1 (by rw [a1]; decide) (adder hc hz (by omega) (by omega) (g2.mono hm.le) (.inr h'))
  obtain ⟨-, -, -, _, hr⟩ := at5799 (by omega) (g2.mono hm.le) a2
  obtain ⟨b, hb⟩ := there1 (by omega) (g2.mono hm) hr
  obtain ⟨h9, h10⟩ := done_at hb a2
  refine ⟨b, by convert h10 using 2; exact hl.symm, (bar_ahead (b := 1) hb h1 (hc.trans h3.symm) z1 hw (by change W.pc u m ∉ barLs 1; rw [a2]; decide) ?_ (by simp [Exec.tcgen05, hb]) (by simp [Exec.tcgen05, h1])).1⟩
  have := cntL_mono (L := barLs 1) (st := W.st u) hm.le
  have g4 : cntL (barLs 1) (W.st u) iu = 1 := g4
  change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega
end
end World
end Lachesis.MegaMoeEightGpus
