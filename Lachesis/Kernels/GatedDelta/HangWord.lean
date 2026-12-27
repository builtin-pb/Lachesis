import Kernels.GatedDelta.HangOwed

/-! # No lane waits at a word for good

Of all the places at which lanes wait at a word, take the first in the
script. What it asks for has come, for else an earlier place would be
one. And the next phase has not filled, for that follows this very wait.
So the word shows the parity that the lane waits for. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol

variable {k : KLaunch} {d : KDecoded} {P : Paths k d} {bs bt : Nat → Nat → List Beat}

/-- A word that only its initialization wrote answers the first wait. -/
theorem Seed.answer {H : History k d} {c : Fin k.nctas} {J : Journal H c} {w : MbWord} {z : H.E} (s : Seed J w z) (no : ¬J.present w) : Answer H.X (mb c w.off) 0 := by
  obtain ⟨u, r, ev⟩ := s.ev
  have near : sm c w.off ∈ mb c w.off := mb_mem.2 ⟨0, by decide, rfl⟩
  have bytes (l : Loc) : H.X.In z l ↔ l ∈ mb c w.off := by rw [Exec.In, Exec.fp, ev]; rfl
  have wr : H.X.Writes z := by simp [Exec.Writes, Exec.acc?, ev, Op.writes]
  have only {e : H.E} {l : Loc} (hw : H.X.Writes e) (hl : H.X.In e l) (h : l ∈ mb c w.off) : H.X.IsInit e ∨ e = z := by
    by_contra c'
    push Not at c'
    rcases s.use hl h c'.1 with e | ⟨-, -, -, e⟩
    · exact c'.2 e
    · obtain ⟨m, p, e⟩ := e hw; exact no (.inl ⟨m, p, _, e⟩)
  have first {e : H.E} {l : Loc} (hi : H.X.IsInit e) (hl : H.X.In e l) (h : l ∈ mb c w.off) : H.X.co e z :=
    H.ok.wf.co_init _ _ hi wr ⟨l, hl, (bytes l).2 h⟩ fun e => Exec.not_init_own ev (e ▸ hi)
  refine ⟨.mbar (MbState.fresh w.initial.1), rfl, ⟨z, _, near, wr, (bytes _).2 near, fun e hw hl co => ?_⟩, fun e l h hw hl last => ?_, ?_⟩
  · rcases only hw hl near with hi | rfl
    · exact H.ok.co_cycle co (first hi hl near)
    · exact H.ok.wf.co_irrefl _ co
  · rcases only hw hl h with hi | rfl
    · exact (last z wr ((bytes l).2 h) (first hi hl h)).elim
    · simp [Exec.wv, ev, Exec.acc?]
  · simp [Cond.eval, MbState.fresh]

namespace Protocol
open private otherState from Kernels.GatedDelta.ProtocolStateLog

variable {H : History k d} {c : Fin k.nctas} {J : Journal H c} {s : Place k c} {x : MbWord} {m : Nat}

/-- The lanes of B that wait before an update of the state are done once the update is. -/
theorem Journal.Joined.updated (joins : J.Joined) (leadOK : ∀ w < 12, J.lead w < 32) (sel : s.Selected J.lead) (hs : s.op = .wait x m) (warp : s.w = 10) (hi : s.i < tasks k c)
    (hj : s.tick.j < chunks k c s.i) (rank : s.tick.rank < single s.tick.j + 41) (filled : J.Filled delivered (prior k c s.i + s.tick.j + s.i + 1)) : ∃ q, J.atEvent s q := by
  let t : Place k c := ⟨10, J.lead 10, true, s.i, post (single s.tick.j+41) s.tick.j .state false 0 1, leadOK 10 (by decide), .inl ⟨hi, by
    simp only [body, show ¬10 < 4 by decide, show ¬10 < 8 by decide, show (10:Nat) ≠ 8 by decide, show (10:Nat) ≠ 9 by decide, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨s.tick.j, List.mem_range.mpr hj, by simp [second]⟩⟩⟩
  have op : t.op = .arrive delivered (prior k c s.i + s.tick.j + s.i + 1) 0 := by
    simp [t, Place.op, Tick.op, post, Channel.give, Channel.word, Channel.turn, Channel.depth, delivered, Nat.mod_one]
  exact joins.passed (t := t) sel hs ⟨show 10 < 12 by decide, by simp [t]⟩ op warp rfl rank (.inr (.inr (.inl rfl))) filled

theorem unfilled (ok : J.Sound) (joins : J.Joined) (leadOK : ∀ w < 12, J.lead w < 32) (sel : s.Selected J.lead) (hs : s.op = .wait x m) (no : ¬∃ q, J.atEvent s q) : ¬J.Filled x m := by
  intro filled
  obtain ⟨none, hy, hb, hm⟩ := s.waiting hs
  have word : s.tick.channel.word s.tick.back (prior k c s.i + s.tick.j) = x := by
    simp only [Place.op, Tick.op, none, Channel.take, MbOp.wait.injEq] at hs; exact hs.1
  have live : x.live := s.live (p := 0) hs (.inl rfl)
  have zero := Exec.Ring.Mode.valid_slots x.valid
  rcases s.mem with ⟨hi, ht⟩ | ⟨hi, ht⟩
  swap
  · -- behind the last task no phase follows
    obtain ⟨a, ha⟩ := filled 0 zero
    obtain ⟨t, here, op⟩ := ha.locate
    have lt := t.within here.selected op
    obtain ⟨-, back, hj, hu, -⟩ := drain_wait ht
    subst word
    rw [back, hu, hi] at hm
    rw [hi] at lt
    subst hm
    cases y : s.tick.channel <;> simp [y, index, offset, extra, turns, Channel.word, Channel.turn, Channel.depth, back] at lt hj <;> omega
  by_cases state : x.channel = .state
  · have stage : x.stage = 0 := by have := live.1; rw [state] at this; exact Nat.lt_one_iff.1 this
    cases back : x.back with
    | false =>
      obtain rfl : x = delivered := by obtain ⟨_, _, _⟩ := x; simp_all [delivered]
      rw [hb, back] at hm
      obtain ⟨T, rfl⟩ : ∃ T, m = T + 1 := ⟨_, hm.symm⟩
      obtain ⟨a, ha⟩ := filled 0 zero
      obtain ⟨s', q, there, op, -, -⟩ := otherState ha
      have watch := (body_recognized _ _ _ _ _ ht none (.inr (hb.trans back))).1
      rw [hy, hb, back, state] at watch
      have warp : 4 ≤ s.w ∧ s.w < 8 := by
        unfold observers at watch
        split_ifs at watch <;> simp at watch
        omega
      have lt := s.lt
      obtain ⟨a', ha', -⟩ := ok.heard (there.happened op) T (by simp) (32*s.w+s.lane-128) (show _ < 128 by omega)
      obtain ⟨q', ⟨s2, e2, op2, seat⟩, -⟩ := Journal.afterTake (l := ⟨32*s.w+s.lane-128, by omega⟩) ha'
      obtain rfl := sameDelivery hs sel op2 e2.selected (by simp only at seat; omega)
      exact no ⟨_, e2⟩
    | true =>
      obtain rfl : x = returned := by obtain ⟨_, _, _⟩ := x; simp_all [returned]
      rcases returnQuery ht (hy.trans state) (hb.trans back) none with ⟨lo, up, e⟩ | ⟨warp, hj, e⟩
      · have lt := s.lt
        obtain ⟨a, ha⟩ := filled (32*s.w+s.lane-128) (show _ < 128 by omega)
        obtain ⟨t, there, op⟩ := ha.locate
        obtain ⟨-, seat, hu⟩ := t.release op there.selected
        obtain ⟨hi', ht', st, eq, phase⟩ := t.arrived op
        have name : t.tick.channel = .state := congrArg MbWord.channel eq
        have tl := t.lt
        have live := t.turn op
        rw [e] at hm
        rw [name, hu] at phase
        simp [wait, Channel.turn] at hm phase
        have at_ := locate_unique (x := .state) (k := k) (c := c) (i := t.i) (l := s.i) (j := t.tick.j) (r := 0) (by simp [extra]; omega) (by simp [extra]) (by simp [offset, extra]; omega)
        obtain ⟨z, -, rank, -⟩ := (body_linked _ _ _ _ _ ht' (by simp [st])).1 (by rw [name]; decide)
        exact no (J.localWait sel hs there (by omega) (by omega) (.inr ⟨at_.1.symm, by rw [e]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) rank⟩))
      · have hu : s.tick.u = 1 := congrArg Tick.u e
        rw [hy, hb, back, state, hu] at hm
        simp [Channel.turn] at hm
        refine no (joins.updated leadOK sel hs warp hi hj (by rw [show s.tick.rank = _ from congrArg Tick.rank e]; simp [wait]) ?_)
        rw [show prior k c s.i + s.tick.j + s.i + 1 = m by omega]
        exact ok.filledOther (x := returned) (by decide) filled
  by_cases pair : x.channel.paired
  · refine no (joins.paired leadOK sel hs hi ht (by rw [hy]; exact pair) (by rw [hy]; exact state) ?_)
    have := ok.filledOther (m := s.tick.channel.turn s.i (prior k c s.i + s.tick.j) s.tick.u) pair (by rw [← hb, hm]; exact filled)
    subst word; exact this
  · -- the next delivery without a return follows the update of the state
    have why : x.channel.paired = false := Bool.eq_false_iff.2 pair
    have back : x.back = false := by have := live.2; cases h : x.back <;> simp_all
    have stage : x.stage = 0 := by have := live.1; rw [(one_depth why).1] at this; omega
    obtain ⟨watch, hu⟩ := body_recognized _ _ _ _ _ ht none (.inr (hb.trans back))
    have warp : s.w = 10 := by
      unfold observers at watch
      rw [hy, hb, back] at watch
      split_ifs at watch <;> first | assumption | (cases h : x.channel <;> simp [h, Channel.paired] at watch why)
    have hj : s.tick.j < chunks k c s.i := (((body_span (w := s.w) s.lt _ (chunkPairs _ _ _)).every _ ht).2.2.1.1).resolve_right fun h => state (hy ▸ h.1)
    have u0 : s.tick.u = 0 := by rw [hy] at hu; cases h : x.channel <;> simp_all [turns, Channel.paired]
    rw [hy, (one_depth why).2.2, hb, back] at hm
    simp only [Bool.false_eq_true, ite_false] at hm
    obtain ⟨a, ha⟩ := filled 0 zero
    obtain ⟨t, there, op⟩ := ha.locate
    obtain ⟨hi', ht', st, eq, phase⟩ := t.arrived op
    have live' := (t.turn op).resolve_right fun h => state h.1
    rw [show t.tick.channel = x.channel from congrArg MbWord.channel eq, (one_depth why).2.2] at phase
    have later : s.i ≤ t.i := by
      by_contra gt
      have := orderedPrior k c (show t.i+1 ≤ s.i by omega)
      rw [prior] at this; omega
    have ex : x = ⟨x.channel, false, 0⟩ := by obtain ⟨_, _, _⟩ := x; simp_all
    obtain ⟨q, hq, -⟩ := J.log.inputState (x := x.channel) (i := t.i) (j := t.tick.j) (p := 0) (a := a) why live'.1 ⟨.inr rfl, by rw [phase, ← ex]; exact ha⟩
    refine no (joins.updated leadOK sel hs warp hi hj ?_ fun p hp => ?_)
    · have big : post (single s.tick.j+41) s.tick.j .state false 0 1 ∈ body s.w s.lane true (chunks k c s.i) := by
        rw [warp]; simp only [body, show ¬10 < 4 by decide, show ¬10 < 8 by decide, show (10:Nat) ≠ 8 by decide, show (10:Nat) ≠ 9 by decide, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨s.tick.j, List.mem_range.mpr hj, by simp [second]⟩
      refine s.beforeIssue ht none (l := s.lane) (e := true) (y := .state) (b := false) (u := 1) (p := 0) ?_
      rw [u0, hy, hb, back]
      exact one_link why _ _ ((body_linked _ _ _ _ _ big (by simp [post])).2.2.1 rfl rfl rfl)
    · obtain ⟨a, ha, -⟩ := ok.heard hq.2 (prior k c s.i + s.tick.j + s.i + 1) (by omega) p hp
      exact ⟨a, ha⟩

end Protocol

namespace Stall
variable {S : Stall k d} {h : ∀ t, P.Halt S.H t} {L : Paths.Ledger h bs} {u : Thread k} {c : Fin k.nctas}

theorem Stands.absent {kept : P.Kept bt} {s : Place k c} (st : Stands kept L s u) : ¬∃ q, (Paths.Halt.journal h kept c).atEvent s q := by
  rintro ⟨q, v, i, vc, vw, vl, ve, at_, -⟩
  obtain rfl : v = u := by
    have := st.warp; have := st.lane
    refine Prod.ext (vc.trans st.blk.symm) (Fin.ext ?_)
    unfold wp at *; unfold ln at *; omega
  obtain ⟨y, hy, mark⟩ := at_.item
  have here : lined v = script k c s.w s.lane s.elect := by
    rw [lined, elected_iff (h := h) kept vc, st.sel.2, vc, st.lane, st.warp]
  have spot := st.spot
  rw [here] at spot
  have less := (script_lt s.lt at_.spot spot).not.2 (Earlier.irrefl _ _)
  have grow : (((h v).tags.take (i+1)).filterMap Tree.mark).length ≤ lines h v := ((List.take_prefix ..).filterMap _).length_le
  rw [List.take_add_one, show (h v).tags[i]? = _ from hy, List.filterMap_append, List.length_append] at grow
  simp [mark] at grow
  exact less (by change (((h v).tags.take i).filterMap Tree.mark).length < _; omega)

/-- The lane at the first of the places does not wait for good. -/
theorem Stands.goes (fin : ∀ t, (h t).last = .done ∨ (h t).post ≠ []) (tuned : Tuned bs) (closes : Closes k bs) {kept : P.Kept bt} {s : Place k c} (st : Stands kept L s u)
    (first : ∀ (s' : Place k c) (u' : Thread k), Stands kept L s' u' → ¬Earlier s'.i s'.tick s.i s.tick) : False := by
  obtain ⟨x, m, hs, a⟩ := st.word
  obtain ⟨x', j, b, v, sk, tick, -⟩ := a
  let J := Paths.Halt.journal h kept c
  have ok : J.Sound := Paths.Halt.sound h kept c
  have leadOK : ∀ w < 12, J.lead w < 32 := fun w _ => Nat.mod_lt _ (by decide)
  have live : x.live := s.live (p := 0) hs (.inl rfl)
  have zero := Exec.Ring.Mode.valid_slots x.valid
  have done (j : Nat) (hj : m = j+1) : J.Filled x j := fun p hp => by
    subst hj
    obtain ⟨s', sel, op⟩ := provider leadOK live hp (s.required hs)
    by_contra no
    obtain ⟨s2, u2, st2, lt⟩ := owed fin tuned closes kept L op sel fun ⟨e, he⟩ => no ⟨e, he.happened op⟩
    exact first _ _ st2 (lt.trans (dependency s'.mem s'.lt s.mem s.lt op hs (Nat.lt_succ_self _)))
  have missing : ¬J.Filled x m := unfilled ok (Paths.Halt.joined h kept c) leadOK st.sel hs st.absent
  have ans : Answer S.H.X (mb c x.off) m := by
    by_cases now : J.present x
    · exact ok.answer now done missing
    cases m with
    | succ j => obtain ⟨a, ha⟩ := done j rfl 0 zero; exact (now (.inl ⟨_, _, a, ha⟩)).elim
    | zero =>
      obtain ⟨r, hr, _, _, h0, -⟩ := sk.at_.record tick
      obtain ⟨a, ha⟩ := sk.before (i := (h u).pre.length) (q := 0) (n := 0) (z := _) (.inr ⟨rfl, by decide⟩) (by
        rw [ownAt, show S.runs u = S.H.runs u from rfl, hr, Option.bind_some, h0]; rfl)
      obtain ⟨z, sd⟩ := L.seed kept (mem_seeds x live.1) st.blk ha (sk.at_.ahead tick)
      exact sd.answer now
  refine (ans.answersLast ?_ ⟨_, _, _, _, _, _, sk.ev⟩).not_blocked (S.blocked _ sk.waits)
  rw [Exec.fp, sk.ev]; exact congrArg (fun c : Fin k.nctas => mb c x.off) st.blk

theorem over (S : Stall k d) (hc : ∀ H : History k d, P.Checked H) (kept : P.Kept bt) (tuned : Tuned (ahead bt)) (closes : Closes k (ahead bt)) : False := by
  classical
  obtain ⟨L0⟩ := Paths.Halt.ledger (fun t => (Paths.Checked.halt (hc S.H) t).some) kept.root
  choose h fin using halted L0 (hc S.H)
  obtain ⟨L⟩ := Paths.Halt.ledger h kept.root
  -- a thread that waits
  obtain ⟨t, x, p, j, y, b, sk⟩ : ∃ t x p j y b, Stuck L t x p j y b := by
    obtain ⟨e, he, no⟩ := S.hang.2.2.2.1
    obtain ⟨t, q, p, z, ev⟩ := he
    obtain ⟨b, hb, -⟩ := S.hang.held e ⟨_, _, _, _, ev⟩ no
    obtain ⟨t, q, p, y, ev⟩ := hb.thread
    refine (stop L t (fin t)).elim (fun done => (hb.1 ?_).elim) fun ⟨x, p, j, y, b, s⟩ => ⟨t, x, p, j, y, b, s⟩
    have bl := hb.2.1
    cases y with
    | acc y =>
      obtain ⟨_, _, _, hn, _⟩ := id S.ex.upTo
      obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn ev
      refine waited L ev (by simpa [Exec.blocks, Exec.acc?, ev] using bl) ?_
      obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 hj
      have lt := (List.getElem?_eq_some_iff.1 (show (S.H.runs t)[i]? = _ from hr)).1
      rcases (h t).stop with ⟨no, -⟩ | ⟨_, _, a, next, _, _, hq, -⟩
      · rwa [(h t).runs, no, List.append_nil] at lt
      · rw [done] at hq; cases hq
    | _ => simp [Exec.blocks, Exec.acc?, ev] at bl
  have some : rem L t ≠ [] := by obtain ⟨b', e, -⟩ := sk.beat; rw [rem, e]; simp
  by_cases words : ∃ (s : Place k t.1) (u : Thread k), Stands kept L s u
  · let r (a b : Place k t.1 × Thread k) : Prop := Prod.Lex (· < ·) (· < ·) (a.1.i, a.1.tick.rank) (b.1.i, b.1.tick.rank)
    have wf : WellFounded r := InvImage.wf (fun a : Place k t.1 × Thread k => (a.1.i, a.1.tick.rank)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    obtain ⟨s, u, su⟩ := words
    obtain ⟨⟨s, u⟩, st, min⟩ := wf.has_min {a | Stands kept L a.1 a.2} ⟨⟨s, u⟩, su⟩
    exact Stands.goes fin tuned closes st fun s' u' st' lt => min ⟨s', u'⟩ st' (Prod.lex_def.2 lt)
  -- no lane waits at a word, so all are at the last barrier or done
  have quiet {u : Thread k} (hu : u.1 = t.1) {w : MbWord} {m : Nat} (a : AtWord L u w m) : False := by
    obtain ⟨s, st⟩ := a.stands kept hu; exact words ⟨s, u, st⟩
  have split {c w : Nat} (hw : w < 8) : ∃ A R, ahead bt c w = A ++ .bar .finish :: R ∧ (∀ b ∈ R, b.key = true → ∃ o, b = .op o) ∧ .bar .finish ∉ A ∧ .bar .finish ∉ R := by
    obtain ⟨one, A, R, e, h1, -⟩ := closes.last (c := c) (w := w) (l := 0) (e := false) hw
    rw [e, List.count_append, List.count_cons_self] at one
    exact ⟨A, R, e, h1, fun m => by have := List.count_pos_iff.2 m; omega, fun m => by have := List.count_pos_iff.2 m; omega⟩
  have low {w : Nat} (h : (Bar.finish.seat w).isSome) : w < 8 := by simp only [Bar.seat] at h; split_ifs at h <;> first | assumption | simp at h
  have none {t' : Thread k} (ht : t'.1 = t.1) := opened (L := L) (t := t') (z := .finish) (Q := (· ≠ .bar .finish)) fin tuned (fun c w _ hs => by
    obtain ⟨A, R, e, -, h1, h2⟩ := split (c := c) (low hs)
    exact ⟨A, R, e, fun b hb e => h1 (e ▸ hb), h2⟩) fun u hu tu {b r} e => not_not.2 (by
      have hu := hu.trans ht
      have key := tu.head fin tuned.takes e
      obtain ⟨v, vc, -, -, most, tip⟩ := lead (L := L) fin tuned u
      have sub := most u rfl rfl
      rw [e, List.filter_cons_of_pos key] at sub
      rcases tip with e' | ⟨_, _, a⟩ | ⟨r', e'⟩
      · rw [e'] at sub; cases List.suffix_nil.1 sub
      · exact (quiet (vc.trans hu) a).elim
      have mem := (List.mem_filter.1 (sub.subset (.head _))).1
      rw [e'] at mem
      rcases List.mem_cons.1 mem with m | m
      · exact m
      obtain ⟨A, R, ea, ops, h1, h2⟩ := split (c := v.1) (low (tuned.fit v.1 _ .finish (S.setup.wp_lt v) ((rem_suffix L v).subset (by rw [e']; exact .head _))))
      obtain ⟨q, hq⟩ := rem_suffix L v
      rw [e', ea] at hq
      have := one_place hq h1 h2
      subst this
      have := List.append_cancel_left hq
      obtain ⟨o, rfl⟩ := ops b (by rw [← (List.cons.inj this).2]; exact m) key
      rcases tu.tip fin tuned.takes with e2 | ⟨_, _, a⟩ | ⟨z, x, p, j, y, b, s, le, sp⟩
      · rw [e2] at e; cases e
      · exact (quiet hu a).elim
      · rw [rem, sp.now] at e; cases e)
  obtain ⟨f, fc, fw, tf⟩ := top L t
  have over := tf.over fc.symm fw.symm
  cases ef : rem L f with
  | nil => rw [ef] at over; exact some (List.suffix_nil.1 over)
  | cons b r =>
    have key := tf.head fin tuned.takes ef
    obtain ⟨v, vc, vw, tv, most, tip⟩ := lead (L := L) fin tuned f
    have sub := most f rfl rfl
    rw [ef, List.filter_cons_of_pos key] at sub
    rcases tip with e' | ⟨_, _, a⟩ | ⟨r', e'⟩
    · rw [e'] at sub; cases List.suffix_nil.1 sub
    · exact quiet (vc.trans fc) a
    · exact none (vc.trans fc) (by rw [e']; exact .head _)

end Stall
end Lachesis.GatedDelta
