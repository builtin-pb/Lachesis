import Kernels.MegaMoe.OthersH

/-! # Nobody halts at the free of the columns -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec}

/-- Behind a block's own free its columns are free, and behind the other's they stay so. -/
theorem freed_own {ts : List TmemState} {n : Nat} (hn : n < ts.length) : (Cond.freed n 0 16).eval (((Upd.dealloc n 0 16).eval (.tmem ts)).getD (.tmem ts)) = some true := by
  simp only [Upd.eval, List.getElem?_eq_getElem hn, Option.any_some]
  split
  · simp only [Option.getD_some, Cond.eval, List.getElem?_modify_eq, List.getElem?_eq_getElem hn, Option.map_some, TmemState.holds, Nat.zero_div, Nat.zero_mod]
    cases h : ts[n].sizes <;> simp [h]
  · rename_i h; simp only [Option.getD_none, Cond.eval, List.getElem?_eq_getElem hn, Option.map_some]; simpa using h
theorem freed_other {ts : List TmemState} {m n : Nat} (hn : m ≠ n) (h : (Cond.freed n 0 16).eval (.tmem ts) = some true) : (Cond.freed n 0 16).eval (((Upd.dealloc m 0 16).eval (.tmem ts)).getD (.tmem ts)) = some true := by
  simp only [Upd.eval]
  split
  · simpa [Cond.eval, List.getElem?_modify, hn] using h
  · exact h

namespace World
/-- A wait of a thread is before each update that the thread makes later. -/
theorem wait_holds {q b : W.E} {t : Thread k} {i j jq jb : Nat} {x : Access Loc Empty .thread} {fp : List Loc} {s : Strength (Rd × Wr)} {o : Upd} {w : Option (Use .thread)} {v : Val} (hq : W.H.ev q = .own t (t, i) jq (.acc x)) (hx : x.op.blocks = true) (hb : W.H.ev b = .own t (t, j) jb (.acc ⟨fp, .rmw s o w v⟩)) (hlt : i < j ∨ i = j ∧ jq < jb) : W.H.Before q b := by
  have hb' : W.H.blocks q = true := by
    obtain ⟨fp', op⟩ := x
    cases op with
    | rmw s u w v => rcases w with _ | w <;> first | (cases hx; done) | (cases w <;> first | (cases hx; done) | simp [Exec.blocks, Exec.acc?, hq, Op.blocks])
    | read s u v => cases u <;> first | (cases hx; done) | simp [Exec.blocks, Exec.acc?, hq, Op.blocks]
    | _ => cases hx
  exact .single (.inl (.inl ⟨.inl hb', po hq hb hlt, .inr ⟨.inl (by simp [Exec.Writes, Exec.acc?, hb, Op.writes]), .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, hb, Op.reads]))⟩⟩))

/-- One thread of a pair's block frees, once. -/
theorem free_lead (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5399) : wp t = 8 ∧ (196608 : Nat).testBit (2 * wp t + rk t) = true := by
  have h := role hi hp (by rw [hpc]; decide)
  have h1 := List.all_eq_true.1 low_ptr.2.2 (2 * wp t + rk t) (List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega))
  rw [hpc] at h
  rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
  have h2 := rk_lt t
  have h3 : wp t = 8 := by omega
  exact ⟨h3, by rw [h3]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ h2⟩
theorem shun5396 (h : wp t = 8) : W.Shuns t [(5396, 5400)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br (r := 4921) (c := .binary (.setp .ne 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 0)) (by decide +kernel) (by decide +kernel) (fun i h1 h2 h3 => by
    have h4 : W.ρ t i 284 = wp t := (fit h1.le h2 (by omega)).1.base 284 rfl
    simp only [Term.eval, op_add, op_ne, h4, h]; decide) (by decide)
theorem once5399 (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hp : W.Past t i) (hq : W.Past t j) (h : W.pc t i = 5399) (h' : W.pc t j = 5399) : i = j := by
  obtain ⟨h1, h2⟩ := free_lead hi hp h
  have hT : tabX 196608 [(5396, 5400)] e5399 [(5399, 1)] = true := by have := a5399; rw [Bool.and_eq_true] at this; exact this.1
  refine (W.way t).visit_eq h h' ?_
  rw [cnt_at (a := 0) hT h2 (shun5396 h1) hi hp (by rw [h]; rfl), cnt_at (a := 0) hT h2 (shun5396 h1) hj hq (by rw [h']; rfl)]

/-- What stands in the free's record. -/
theorem freed_at (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5399) (h : W.Done t i ∨ W.Rests t i) (h0 : ln t = 0) : ∃ e v, W.H.ev e = .own t (t, i) 2 (.acc (freeA (ld t.1) (rk t) v)) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at5399 hr hpc
  rcases h with hd | ⟨j, a, hh, hno⟩
  · have hm : (line (W.pc t i)).2.mask.isSome := by rw [show line (W.pc t i) = _ from hl]; rfl
    have hf := W.all_good hr hm hd hp
    have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases N.next with h1 | h1
      · exact h1
      · rw [h1.fail] at hf; cases hf
    obtain ⟨x, told, pick, m, v2, rest, ok, h1, -, h2⟩ := dealloc_rest W.set N hv hl ha hn
    obtain ⟨-, v0, v1, cs, -, rfl⟩ := h2.resolve_left fun h => h.1 h0
    rcases meet_two (by fullmask) h1 with ⟨l2, h3⟩ | h3
    · obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h3]; rfl) : ownAt W.runs t i 2 0 = some (.acc (freeA (ld t.1) (rk t) v0)))
      exact ⟨e, _, he⟩
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  · obtain ⟨-, -, rc, hr', hv, -⟩ := hh.wait hno
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨x, told, pick, m, v2, rest, ok, h1, -, h2⟩ := dealloc_rest W.set N hv hl ha hn
    obtain ⟨-, v0, v1, cs, -, rfl⟩ := h2.resolve_left fun h => h.1 h0
    obtain ⟨j', rfl, ⟨m', h4⟩, h5⟩ := hh.own_stage hno hr (by fullmask) h1
    have hj : 0 < j' := by
      rcases j' with _ | j'
      · exfalso
        have hb := hh.blocks
        rcases m' with _ | _ | m' <;> simp at h4 <;> subst h4 <;> cases hb
      · omega
    obtain ⟨e, he⟩ := hh.before (j' := 2) (m := 0) (by omega) ((own_of hr).2 (by rw [h5 0 (by simp)]; rfl))
    exact ⟨e, _, he⟩

/-- The grant stands alone in its stage. -/
theorem grant_stage {e : W.E} {c b : Nat} {z : Val} (he : W.H.ev e = .own t (t, i) j (.acc (grantA c b z))) (hpc : W.pc t i = 146) : ∃ rc y, (W.runs t)[i]? = some rc ∧ rc.own[j]? = some [y] := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, hn⟩ := at146 hr hpc
  have N := W.nx hr
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set N (valid_of_ev he (by simp) hr) hl hn
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · cases h3
  obtain ⟨st, h5, -⟩ := Option.bind_eq_some_iff.1 h4
  obtain ⟨y, rfl⟩ := h2.one h5
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  rcases meet_two (by fullmask) h1 with ⟨l2, h7⟩ | h7
  · refine ⟨_, y, hr, ?_⟩
    rw [h7, ← h5]
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 h5).1
  · exfalso; rw [h7] at hm; simp at hm

/-- A block's columns are freed once. -/
theorem free_same {x y : W.E} {c c' n n' : Nat} {z z' : Val} (hx : W.H.ev x = .own t (t, i) 2 (.acc (freeA c n z))) (hy : W.H.ev y = .own u (u, j) 2 (.acc (freeA c' n' z'))) (hpc : W.pc t i = 5399) (hpc' : W.pc u j = 5399) (h0 : ln t = 0) (h0' : ln u = 0) (hc : t.1 = u.1) : x = y := by
  obtain rfl : t = u := thr_ext (congrArg Fin.val hc) ((free_lead (ev_len hx) (past_of hx) hpc).1.trans (free_lead (ev_len hy) (past_of hy) hpc').1.symm) (h0.trans h0'.symm)
  obtain rfl := once5399 (ev_len hx) (ev_len hy) (past_of hx) (past_of hy) hpc hpc'
  have hr := List.getElem?_eq_getElem (ev_len hx)
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at5399 hr hpc
  obtain ⟨_, told, pick, m, v2, rest, ok, h1, -, h2⟩ := dealloc_rest W.set N (valid_of_ev hx (by simp) hr) hl ha hn
  obtain ⟨-, v0, v1, cs, hcs, rfl⟩ := h2.resolve_left fun h => h.1 h0
  -- both are the first event of one stage
  obtain ⟨name, inj, nm⟩ := W.named
  have first : ∀ {x : W.E} {c n : Nat} {z : Val}, W.H.ev x = .own t (t, i) 2 (.acc (freeA c n z)) → name x = .own t i 2 0 := fun {x c n z} hx => by
    obtain ⟨i3, n3, q1, q2, q3⟩ := Prog.own_name nm hx
    cases q1
    replace q3 := (own_of hr).1 q3
    rcases meet_two (by fullmask) h1 with ⟨l2, h7⟩ | h7
    · rw [h7] at q3
      rcases n3 with _ | _ | n3
      · exact q2
      · exfalso
        simp [syncEvs] at q3
        exact (hcs c 2).2 (by rw [q3.1]; exact List.mem_singleton_self _)
      · simp [syncEvs] at q3
    · rw [h7] at q3; simp at q3
  exact inj ((first hx).trans (first hy).symm)

/-- **The pair's grant comes before each of its frees.** -/
theorem grant_first {w x : W.E} {c b n n' : Nat} {z z' : Val} (hw : W.H.ev w = .own t (t, i) n (.acc (grantA c b z))) (hpc : W.pc t i = 146) (hx : W.H.ev x = .own u (u, j) 2 (.acc (freeA c n' z'))) (hpc' : W.pc u j = 5399) : W.H.co w x := by
  have wx : W.H.Writes x := by simp [Exec.Writes, Exec.acc?, hx, Op.writes]
  have lx : W.H.In x (.alloc c 2) := by simp [Exec.In, Exec.fp, hx, Ev.fp]
  have ww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes]
  have lw : W.H.In w (.alloc c 2) := by simp [Exec.In, Exec.fp, hw, Ev.fp]
  have giver : ∀ {y : W.E}, W.H.In y (.alloc c 2) → W.H.Writes y → W.H.IsInit y ∨ (∃ (t : Thread k) (i b : Nat) (v : Val), W.H.ev y = .own t (t, i) 2 (.acc (grantA c b v)) ∧ W.pc t i = 146 ∧ ln t = 0 ∧ rk t = 0 ∧ c = ld t.1) ∨ ∃ (t : Thread k) (i n : Nat) (v : Val), W.H.ev y = .own t (t, i) 2 (.acc (freeA c n v)) ∧ W.pc t i = 5399 ∧ c = ld t.1 := fun {y} hl hy => by
    by_cases hi : W.H.IsInit y
    · exact .inl hi
    right
    obtain ⟨t, i, j, b, e1, e2, e3, e4, -, rfl, ⟨e5, e6, p, v, rfl⟩ | ⟨e5, v, rfl⟩⟩ := alloc_giver hl hi hy
    · exact .inl ⟨t, i, p, v, e1, e5, e3, e6, e4⟩
    · exact .inr ⟨t, i, _, v, e1, e5, e4⟩
  obtain ⟨h0, hr0, hc, rfl⟩ : ln t = 0 ∧ rk t = 0 ∧ c = ld t.1 ∧ n = 2 := by
    rcases giver lw ww with h | ⟨_, _, _, _, h, -, h1, h2, h3⟩ | ⟨_, _, _, _, h, -⟩
    · exact absurd h (not_init_own hw)
    · rw [hw] at h; cases h; exact ⟨h1, h2, h3, rfl⟩
    · rw [hw] at h; cases h
  have hwp := warp146 (ev_len hw) (past_of hw) hpc
  have bef : ∀ {y : W.E} {u : Thread k} {j n : Nat} {v : Val}, W.H.ev y = .own u (u, j) 2 (.acc (freeA c n v)) → W.pc u j = 5399 → c = ld u.1 → W.H.Before w y := fun {y u j n v} hy hp hcu => by
    obtain ⟨a', b', ia, ib, x, x', g1, g2, g3, g4, g5, g6, -⟩ := dawned hy (by rw [hp]; decide) (u := t) (hc.symm.trans hcu)
    have hia : i < ia := by
      have c1 := cnt_at (a := 0) tab146 (mask146 hwp) shuns_nil (ev_len hw) (past_of hw) (by rw [hpc]; rfl)
      have c2 := cnt_at (a := 1) tab146 (mask146 hwp) shuns_nil (ev_len g4) (past_of g4) (by rw [g2]; rfl)
      by_contra hc
      have := (W.way t).cnt_mono (K := 146) (show ia ≤ i by omega)
      omega
    exact (wait_holds hw rfl g4 (.inl hia)).trans (g6.trans (wait_holds g5 rfl hy (.inl g1)))
  have hne : w ≠ x := by rintro rfl; rw [hw] at hx; cases hx
  refine (W.ha.wf.co_total w x ww wx ⟨_, lw, lx⟩ hne).resolve_right fun hco => ?_
  obtain ⟨s, hs⟩ := W.ha.wf.rf_total w _ (by simp [Exec.Reads, Exec.acc?, hw, Op.reads]) lw
  obtain ⟨s1, -, s2, -⟩ := W.ha.wf.rf_wf _ _ _ hs
  rcases giver s2 s1 with q1 | ⟨t2, i2, b2, v3, q1, q2, q3, q4, q5⟩ | ⟨t2, i2, n2, v3, q1, q2, q3⟩
  · exact (W.ha.rmw_source hs ww).2 x (Exec.AtomicWith.of_obj hx hw rfl rfl) ⟨W.ha.wf.co_init s x q1 wx ⟨_, s2, lx⟩ fun e => (not_init_own hx) (e ▸ q1), hco⟩
  · obtain rfl : t2 = t := lead_is (warp146 (ev_len q1) (past_of q1) q2) hwp q3 h0 (q5.symm.trans hc) (q4.trans hr0.symm)
    obtain rfl := once146 (ev_len q1) (ev_len hw) (past_of q1) (past_of hw) q2 hpc
    obtain ⟨rc', y, p4, p5⟩ := grant_stage hw hpc
    exact W.ha.rf_self (own_one p4 p5 q1 hw ▸ hs) (not_init_own hw)
  · exact W.ha.time.1 _ ((bef q1 q2 q3).tail (.inr (.inr ⟨_, hs⟩)))

/-- What a free leaves in the word. -/
theorem free_leaves {x y : W.E} {r : Thread k × Nat} {c n : Nat} {z : Val} (hx : W.H.ev x = .own t r j (.acc (freeA c n z))) (h : W.H.rf y (.alloc c 2) x) : ∃ ts, W.H.wv y = .tmem ts ∧ ts.length = 2 ∧ W.H.wv x = ((Upd.dealloc n 0 16).eval (.tmem ts)).getD (.tmem ts) := by
  obtain ⟨h1, h2, h3, -⟩ := W.ha.wf.rf_wf _ _ _ h
  obtain ⟨ts, h4, h5⟩ := word_two W h1 h3
  obtain rfl : z = .tmem ts := by simpa [Exec.rv, Exec.acc?, hx, Op.rv?, Op.mapR] using word_read h2 (by simp [Exec.fp, hx, Ev.fp]) h h4
  exact ⟨ts, h4, h5, by simp only [Exec.wv, hx, Exec.acc?, Op.rmw_mapR]⟩

/-- **Nobody halts at the free**, if the pair's other block has come to it. -/
theorem no_5399 (S : W.Stopped) (H : ∀ u : Thread k, wp u = 8 → u.1.val = pr t.1 → W.Comes u 5399 0) (hpc : W.pc t i = 5399) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hno⟩
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at5399 hr hpc
  -- it waits for the other block
  obtain ⟨v2, rfl⟩ : ∃ v2, a = freedA (ld t.1) (1 - rk t) v2 := by
    obtain ⟨x, told, pick, m, v2, rest, ok, h1, hm, h2⟩ := dealloc_rest W.set N hv hl ha hn
    obtain ⟨j', rfl, ⟨m', h4⟩, -⟩ := h.own_stage hno hr (by fullmask) h1
    obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    have wait : st ∈ m → a = freedA (ld t.1) (1 - rk t) v2 := fun h7 => by
      rcases hm with rfl | rfl
      · cases h7
      · rw [List.mem_singleton.1 h7] at h6
        have := List.mem_of_getElem? h6
        simpa using this
    have hb := h.blocks
    rcases h2 with ⟨-, rfl⟩ | ⟨-, v0, v1, cs, -, rfl⟩
    · exact ⟨_, wait (List.mem_of_getElem? h5)⟩
    · rcases j' with _ | j'
      · exfalso
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h5; subst h5
        have := List.mem_of_getElem? h6
        simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl <;> cases hb
      · exact ⟨_, wait (List.mem_of_getElem? (by simpa using h5))⟩
  -- where the other block has freed
  have hct := W.set.cta t
  have hpr : pr t.1 < 148 ∧ ld (pr t.1) = ld t.1 ∧ pr t.1 % 2 = 1 - rk t := by unfold pr ld rk; omega
  obtain ⟨u, u1, u2, u3⟩ := W.thread (pr t.1) 8 0 hpr.1 (by decide) (by decide)
  obtain ⟨iu, hiu, hpu, hpcu, -, hu⟩ := H u u2 u1
  obtain ⟨f, vf, hf⟩ := freed_at hiu hpu hpcu hu u3
  rw [u1, hpr.2.1, show rk u = 1 - rk t by unfold rk at hpr ⊢; rw [u1]; exact hpr.2.2] at hf
  have wf : W.H.Writes f := by simp [Exec.Writes, Exec.acc?, hf, Op.writes]
  have lf : W.H.In f (.alloc (ld t.1) 2) := by simp [Exec.In, Exec.fp, hf, Ev.fp]
  have rd : ∀ {x : W.E} {t' : Thread k} {i' n : Nat} {v : Val}, W.H.ev x = .own t' (t', i') 2 (.acc (freeA (ld t.1) n v)) → ∃ y, W.H.rf y (.alloc (ld t.1) 2) x := fun hx =>
    W.ha.wf.rf_total _ _ (by simp [Exec.Reads, Exec.acc?, hx, Op.reads]) (by simp [Exec.In, Exec.fp, hx, Ev.fp])
  have hrt := rk_lt t
  have good : (Cond.freed (1 - rk t) 0 16).eval (W.H.wv f) = some true := by
    obtain ⟨y, hy⟩ := rd hf
    obtain ⟨ts, -, h2, h3⟩ := free_leaves hf hy
    rw [h3]; exact freed_own (by omega)
  -- the last write is one of the two frees, and then the other's stands before the own
  obtain ⟨w, hw⟩ := S.last_ (.alloc (ld t.1) 2)
  have hwv : (Cond.freed (1 - rk t) 0 16).eval (W.H.wv w) = some true := by
    by_cases hwf : w = f
    · rw [hwf]; exact good
    have hco : W.H.co f w := (W.ha.wf.co_total f w wf hw.1 ⟨_, lf, hw.2.1⟩ (Ne.symm hwf)).resolve_right (hw.2.2 f wf lf)
    obtain ⟨t', i', j', b', e1, e2, e3, e4, -, rfl, ⟨e5, e6, x, y, rfl⟩ | ⟨e5, y, rfl⟩⟩ := alloc_giver hw.2.1 (not_init_last hw wf lf (not_init_own hf)) hw.1
    · exact absurd (grant_first e1 e5 hf hpcu) (hw.2.2 f wf lf)
    have hrk : rk t' = rk t := by
      by_contra hne
      refine hwf (free_same e1 hf e5 hpcu e3 u3 (Fin.ext ?_))
      rw [u1]; have := rk_lt t'; unfold rk pr ld at *; omega
    obtain ⟨s, hs⟩ := rd e1
    obtain ⟨s1, -, s2, -⟩ := W.ha.wf.rf_wf _ _ _ hs
    obtain ⟨c1, c2⟩ := W.ha.rmw_source hs hw.1
    have between : ¬W.H.co s f := fun h => c2 f (Exec.AtomicWith.of_obj hf e1 rfl rfl) ⟨h, hco⟩
    obtain rfl : s = f := by
      by_contra hsf
      by_cases hi : W.H.IsInit s
      · exact between (W.ha.wf.co_init s f hi wf ⟨_, s2, lf⟩ hsf)
      obtain ⟨t2, i2, j2, b2, q1, q2, q3, q4, -, rfl, ⟨q5, q6, x, y, rfl⟩ | ⟨q5, y, rfl⟩⟩ := alloc_giver s2 hi s1
      · exact between (grant_first q1 q5 hf hpcu)
      by_cases h2 : t2.1 = t'.1
      · exact W.ha.rf_self (free_same q1 e1 q5 e5 q3 e3 h2 ▸ hs) (not_init_own e1)
      · refine hsf (free_same q1 hf q5 hpcu q3 u3 (Fin.ext ?_))
        have h3 : t2.1.val ≠ t'.1.val := fun h => h2 (Fin.ext h)
        rw [u1]; have := rk_lt t'; unfold rk pr ld at *; omega
    obtain ⟨ts, h2, -, h3⟩ := free_leaves e1 hs
    rw [h3]; exact freed_other (by omega) (h2 ▸ good)
  have := h.obj S (v0 := W.H.wv w) (by obtain ⟨ts, h, -⟩ := word_two W hw.1 hw.2.1; rw [h]; rfl) (List.mem_singleton_self _) fun w' l h1 h2 => by rw [List.mem_singleton.1 h1] at h2; rw [last_unique h2 hw]
  rw [show ((freedA (ld t.1) (1 - rk t) v2).op.withVal (W.H.wv w)).answers = true by simp [Op.withVal, Op.answers, hwv]] at this
  cases this
end World
end Lachesis.MegaMoe
