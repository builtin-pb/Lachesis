import Kernels.SparseScores.Pass

/-! # The barriers of the ring let the first of their waits go -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c o : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

/-- An event of a planned record. -/
theorem ev_of {r : Rec} (hs : Seen k d runs P ts t i x r) (h : (r.own[j]?).bind (·[m]?) = some v) : ∃ e, G.ev e = .own t (t, i) j v :=
  A.he.own_event (by simp only [ownAt, A.in_runs hs.rec_, Option.bind_some]; exact h)

theorem unit_done {i0 : E} (hd : D i0) (h : G.issueOf e = some i0) : D e := A.hh.2.2.1 e i0 hd h

/-- An event of a stage with one is it. -/
theorem only_ {r : Rec} {y y' : Ev Loc} {a b : E} (hs : Seen k d runs P ts t i x r) (h : r.own[j]? = some [v]) (h1 : G.ev a = .own t (t, i) j y) (h2 : G.ev b = .own t (t, i) j y') : a = b := by
  obtain ⟨name, inj, -, hn, -⟩ := A.he
  obtain ⟨n, j1, a1, b1, c1⟩ := Prog.own_name hn h1
  obtain ⟨n', j2, a2, b2, c2⟩ := Prog.own_name hn h2
  cases a1; cases a2
  simp only [ownAt, A.in_runs hs.rec_, Option.bind_some, h] at c1 c2
  rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at c1 c2
  exact inj (b1.trans b2.symm)

include hp hH in
/-- A thread that waits at an entry has done nothing after it. -/
theorem not_past (h : Halt k d runs G D P ts F' t x i j acc b) (hx : x.at_ k t.1 < x'.at_ k t.1) (hc : Play.Came k d runs P ts F' t i' x') {e : {e // D e}} (he : H.ev e = .own t (t, i') j' v) : False := by
  have W := A.play hp hH
  obtain ⟨i2, r2, hlt, hs⟩ := W.came_past hc (A.came_mem h.came) hx
  have hi : i = i2 := by
    rcases h.came with ⟨r, h1⟩ | ⟨h1, F, h2⟩
    · exact (W.once h1 hs rfl).1
    · -- its record is not among those made
      have hl := (A.L t).path.split
      exfalso
      have h3 : x ∈ (ts t).filterMap id := List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hs.tag, rfl⟩
      have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (ln t)).1
      unfold plan at hl
      rw [hl.1, h2] at hsp
      have := (List.pairwise_append.1 hsp).2.2 x h3 x List.mem_cons_self
      omega
  subst hi
  exact h.waits.1 (A.he.before A.hh _ _ e.2 (A.po (r := (t, i)) (r' := (t, i')) h.ev ((ev_iff hp e).1 he) (.inl hlt)))

include hp in
/-- A signal of a planned record whose events are done. -/
theorem signal_done {r : Rec} {c : AsyncOp} {uu jj : Nat} {fp : Fp} {up : Upd} {w : Val} (hs : Seen k d runs P ts t i x r) (hd : ∀ e j v, G.ev e = .own t (t, i) j v → D e) (h1 : (r.own[0]?).bind (·[uu]?) = some (.issue c)) (h2 : (r.unit[uu]?).bind (·[jj]?) = some (.signal fp up w)) :
    ∃ e i0 : {e // D e}, H.ev i0 = .own t (t, i) 0 (.issue c) ∧ H.ev e = .unit i0 (.signal fp up w) := by
  obtain ⟨e, i0, b1, he, hi0, name, hb1⟩ := A.he.unit_event (t := t) (n := i) (u := uu) (j := jj) (A.in_runs hs.rec_) h2 (x := .issue c) (by simp only [ownAt, A.in_runs hs.rec_, Option.bind_some]; exact h1)
  have hdi := hd _ _ _ hi0
  have hde := A.unit_done hdi (e := e) (by simp [issueOf, he])
  obtain ⟨fp1, op⟩ := b1
  simp only [Access.mk.injEq] at hb1
  obtain ⟨rfl, hb1⟩ := hb1
  refine ⟨⟨e, hde⟩, ⟨i0, hdi⟩, (ev_iff hp _).2 hi0, ?_⟩
  have h9 := hp.1 ⟨e, hde⟩
  simp only [he] at h9
  cases h10 : H.ev ⟨e, hde⟩ with
  | init => rw [h10] at h9; cases h9
  | own => rw [h10] at h9; cases h9
  | unit i1 b2 =>
    rw [h10] at h9
    simp only [Event.mapE, Event.unit.injEq, Access.mk.injEq] at h9
    obtain ⟨h11, h12, h13⟩ := h9
    obtain ⟨fp2, op2⟩ := b2
    simp only at h12 h13; subst h12
    have : i1 = ⟨i0, hdi⟩ := Subtype.ext h11
    subst this
    rw [← h13] at hb1
    cases op2 <;> simp [Op.mapR, Access.signal] at hb1 ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb1; exact ⟨rfl, rfl, rfl, rfl⟩

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include hp hH hb hmin

/-- A seat whose entry's time is before the first wait's has its arrival. -/
theorem seat_done {w : Wd} {p : Nat} (hw : w.Ok) (hy : y ∈ plan u) (hat : w.At m p u y) (ha : (∃ n tx, y.act = .arrive w.off n tx) ∨ (∃ n o0, y.act = .load n o0 w.off) ∨ y.act = .commit w.off)
    (hlt : 8 * tau k u.1 (wp u) y + 5 < rk k d runs P ts F' G b) : ∃ a, (bars k d runs P ts H).arr w m p a := by
  obtain ⟨i, r, hs, hd⟩ := A.past_ hb hmin hp hH hy hlt
  have hdd := hs.is
  unfold Is at hdd
  have fin {up : Upd} {a i0 : {e // D e}} (h : Play.Hit k d runs P ts H u y w.off up a i0) : ∃ a, (bars k d runs P ts H).arr w m p a := ⟨a, hw, u, y, up, i0, hat, h⟩
  rcases ha with ⟨n, tx, ha⟩ | ⟨n, o0, ha⟩ | ha <;> rw [ha] at hdd
  · cases hdd
    obtain ⟨e, he⟩ := A.ev_of hs (j := 0) (m := 0) rfl
    exact fin (.own (e := ⟨e, hd _ _ _ he⟩) hs ha ((ev_iff hp _).2 he))
  · cases hdd
    obtain ⟨e, i0, h1, h2⟩ := A.signal_done hp hs hd (uu := 0) (jj := 2) (c := .bulkMb) rfl rfl
    exact fin (.sig hs ha h1 h2)
  · cases hdd
    obtain ⟨e, i0, h1, h2⟩ := A.signal_done hp hs hd (uu := 0) (jj := 0) (c := .commit) rfl rfl
    exact fin (.com hs ha h1 h2)

omit hb hmin in
/-- **Whom a wait waits for comes sooner**, and there is one. -/
theorem sooner {w : Wd} {j : Nat} (hw : w.Ok) (hwt : w.Wt m t x) (hj : j < m) : w.Feas k j ∧ ∀ (p : Nat) (u : Thread k) (y : Entry), w.At j p u y → tau k u.1 (wp u) y < tau k t.1 (wp t) x := by
  have hd_ {c i i' : Nat} (h : i ≤ i') : hd k c i ≤ hd k c i' := by have := pre_mono k (c := c) h; unfold hd; omega
  have tl_ {c i i' : Nat} (h : i < i') : tl k c i < hd k c i' := by have := pre_mono k (c := c) (show i + 1 ≤ i' from h); unfold hd tl; omega
  have sj_ {c i i' j j' : Nat} (h : Of k c i j) (h' : Of k c i' j') (hj : j ≤ j') : sj i j ≤ sj i' j' := by
    rcases hj.lt_or_eq with h1 | rfl
    · exact (sj_lt h h' h1).le
    · rw [h.unique h']
  have at_ {u : Thread k} {y : Entry} (h : y.ph = 1) : tau k u.1 (wp u) y = 100 + 1000 * (y.n / 128) + 100 * rank (wp u) + y.n % 128 := by unfold tau; rw [h]; rfl
  have before {c i j j' : Nat} (hi : i < its k c) (ho : Of k c i j) (h : j' ≤ j) : ∃ i' < its k c, Of k c i' j' := by
    rcases h.lt_or_eq with h1 | rfl
    · obtain ⟨i', h2, h3, -⟩ := (A.play hp hH).of_before hi ho h1; exact ⟨i', h2, h3⟩
    · exact ⟨i, hi, ho⟩
  have r0 {w : Nat} (h : w = 12 ∨ w = 13) : rank w = 0 := by rcases h with rfl | rfl <;> rfl
  have r1 {w : Nat} (h : w = 14) : rank w = 1 := by subst h; rfl
  have r2 {w : Nat} (h : w = 15) : rank w = 2 := by subst h; rfl
  have r3 {w : Nat} (h : w < 12) : rank w = 3 := by unfold rank; rw [ite_eq_left h]
  obtain ⟨hph, -, hwt⟩ := hwt
  rw [at_ hph]
  cases w <;> simp only [Wd.Ok, Wd.ix] at hw
  case qFull c s =>
    obtain ⟨h1, m', rfl, hi, hn⟩ := hwt
    have h1 : 2 ≤ rank (wp t) := by rcases h1 with h | h <;> [rw [r3 h]; rw [r2 h]] <;> omega
    refine ⟨by change _ < _; omega, ?_⟩
    rintro p u y ⟨h2, _, _, h3⟩
    have := hd_ (c := c) (show 3 * j + s ≤ 3 * m' + s by omega)
    have h3 : rank (wp u) ≤ 1 ∧ ∃ a < 128, y.n = 128 * hd k c (3 * j + s) + a := by
      rcases h3 with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨a, ha, h, h', -⟩
      · exact ⟨by rw [r0 (.inl h)]; omega, _, by omega, h'⟩
      · exact ⟨by rw [r1 h], _, by omega, h'⟩
      · exact ⟨by rw [r0 (.inl h)]; omega, 6 + a, by omega, by omega⟩
    obtain ⟨h3, a, ha, h4⟩ := h3
    rw [at_ h2]; omega
  case qScale c s =>
    obtain ⟨h1, m', rfl, hi, hn⟩ := hwt
    refine ⟨by change _ < _; omega, ?_⟩
    rintro p u y ⟨h2, _, _, h3, h4⟩
    have := hd_ (c := c) (show 3 * j + s ≤ 3 * m' + s by omega)
    rw [at_ h2, r1 h1, r0 (.inl h3)]
    rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> omega
  case qFree c s =>
    obtain ⟨h1, hi, hn⟩ := hwt
    refine ⟨by change _ < _; omega, ?_⟩
    rintro p u y ⟨h2, _, _, h3⟩
    have := tl_ (c := c) (show 3 * j + s < 3 * m + s by omega)
    have := rank_le (wp u)
    rw [at_ h2]
    rcases h3 with ⟨-, h4, -⟩ | ⟨-, h4, -⟩ <;> omega
  case kFull c s =>
    rcases hwt with ⟨h1, m', rfl, i, hi, ho, hn⟩ | ⟨h1, i, hi, ho, hn⟩
    · refine ⟨before hi ho (by omega), ?_⟩
      rintro p u y ⟨h2, _, i', _, ho', h3⟩
      have := sj_ ho' ho (by omega)
      rw [at_ h2, r2 h1]
      rcases h3 with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨a, ha, h, h', -⟩
      · rw [r0 (.inr h)]; omega
      · rw [r1 h]; omega
      · rw [r0 (.inr h)]; omega
    · refine ⟨before hi ho (by omega), ?_⟩
      rintro p u y ⟨h2, _, i', _, ho', h3⟩
      have := sj_lt ho' ho (by omega)
      have := rank_le (wp u)
      rw [at_ h2]
      rcases h3 with ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨a, ha, h, h', -⟩ <;> omega
  case kScale c s =>
    obtain ⟨h1, m', rfl, i, hi, ho, hn⟩ := hwt
    refine ⟨before hi ho (by omega), ?_⟩
    rintro p u y ⟨h2, _, i', _, ho', h3, h4⟩
    have := sj_ ho' ho (by omega)
    rw [at_ h2, r1 h1, r0 (.inl h3)]
    rcases h4 with ⟨h4, -⟩ | ⟨a, ha, h4, -⟩ <;> omega
  case kFree c s =>
    obtain ⟨h1, i, hi, ho, hn⟩ := hwt
    refine ⟨before hi ho (by omega), ?_⟩
    rintro p u y ⟨h2, _, i', _, ho', h3, h4, -⟩
    have := sj_lt ho' ho (by omega)
    rw [at_ h2, r2 h3]; omega
  case sFull c g =>
    obtain ⟨h1, -, m', rfl, i, hi, ho, hn⟩ := hwt
    refine ⟨before hi ho (by omega), ?_⟩
    rintro p u y ⟨h2, _, i', _, ho', h3, h4, -⟩
    have := sj_ ho' ho (by omega)
    rw [at_ h2, r3 h1, r2 h3]
    obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    all_goals omega
  case sFree c g =>
    obtain ⟨h1, i, hi, ho, hn⟩ := hwt
    refine ⟨before hi ho hj.le, ?_⟩
    rintro p u y ⟨h2, _, i', _, ho', h3, _, h4, -⟩
    have := sj_lt ho' ho hj
    rw [at_ h2, r3 h3]
    obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    all_goals omega

/-- **A barrier of the ring.** -/
theorem wait_goes {q : Bool} {v : Val} (h : Halt k d runs G D P ts F' t x i 1 ⟨mb t.1 o, .read (.strong .acquire .cta) (.wait (.parity q)) v⟩ b) {rc : Rec} (hs : Seen k d runs P ts t i x rc) (ha : x.act = .wait o q) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 1 := A.rk_halt h
  obtain ⟨w, m, hw, hwt, rfl, rfl, hl⟩ := W.stay_seat hs ha
  have hct : t.1.val = w.blk := hwt.2.1
  -- the test before the wait is done, and names what set the barrier up
  have hdd := hs.is
  unfold Is at hdd; rw [ha] at hdd
  obtain ⟨v0, hv0⟩ : ∃ v0, (rc.own[0]?).bind (·[0]?) = some (Ev.acc ⟨mb t.1 w.off, .read (.strong .relaxed .cta) (.test (.parity (odd m))) v0⟩) := by cases hdd; exact ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ := A.ev_of hs hv0
  have hd0 := A.done_before hb h.ev he0 (.inr ⟨rfl, by decide⟩)
  obtain ⟨z0, hz, uz, iz, nz, hez⟩ := W.word_ hw ⟨⟨_, hs⟩, (ev_iff hp ⟨e0, hd0⟩).2 he0⟩ hwt.1 hct
  refine Plan.Rules.parity_answer (m := m) W.rules hH hz (Wd.named _) (fun l => ?_) ⟨t, (t, i), 1, mb t.1 w.off, .cta, v, h.ev⟩ (fun j hj p hp' => ?_) fun hf => ?_
  · simp only [Exec.In, Exec.fp, h.ev, hez, Ev.fp, hct]
  · -- the phase before is full
    obtain ⟨feas, soon⟩ := A.sooner hp hH hw hwt (j := j) (by omega)
    obtain ⟨u, y, hy, hat, hact⟩ := W.seat_entry (m := j) hw hp' (by rw [← hct]; exact A.set.cta t) feas
    refine A.seat_done hp hH hb hmin hw hy hat hact ?_
    have h9 := soon _ _ _ hat
    rw [hr]; omega
  · -- the next phase is not, or this thread would have gone on
    obtain ⟨x', i', j', y', e', h1, h2, h3⟩ := W.gone hw hwt hl hf
    exact A.not_past hp hH h h1 h2 h3
end Hang
end Lachesis.SparseScores.Pf
