import Kernels.MoeGemmSecond.Pass

/-! # The other waits: barriers, grants, the pair's hand-over and the other block's free -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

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
      have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (A.wp8 t)).1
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
theorem seat_done {w : Wd} {p : Nat} (hw : w.Ok) (hy : y ∈ plan u) (hat : w.At m p u y) (ha : (∃ tx s, y.act = .arrive w.blk w.off tx s) ∨ (∃ n o0 f0, y.act = .load n o0 w.blk w.off f0) ∨ y.act = .commit w.off ∧ wp u = 1 ∧ u.1.val = ld w.blk)
    (hlt : 8 * tau k u.1 (wp u) y + 5 < rk k d runs P ts F' G b) : ∃ a, (bars k d runs P ts H).arr w m p a := by
  obtain ⟨i, r, hs, hd⟩ := A.past_ hb hmin hp hH hy hlt
  have hdd := hs.is
  unfold Is at hdd
  have fin {up : Upd} {a i0 : {e // D e}} (h : Play.Hit k d runs P ts H u y w.blk w.off up a i0) : ∃ a, (bars k d runs P ts H).arr w m p a := ⟨a, hw, u, y, up, i0, hat, h⟩
  rcases ha with ⟨tx, s, ha⟩ | ⟨n, o0, f0, ha⟩ | ⟨ha, hw1, hu⟩
  · rw [ha] at hdd
    cases hdd with
    | arrive =>
      obtain ⟨e, he⟩ := A.ev_of hs (j := 0) (m := 0) rfl
      exact fin (.own (e := ⟨e, hd _ _ _ he⟩) hs ha ((ev_iff hp _).2 he))
  · rw [ha] at hdd
    cases hdd with
    | @load _ _ _ _ _ _ _ _ v s g hs' hg hf' =>
      obtain ⟨e, i0, h1, h2⟩ := A.signal_done hp hs hd (uu := 0) (jj := 2) (c := .bulkMb) rfl rfl
      exact fin (.sig hs ha h1 h2)
  · rw [ha] at hdd
    have hcc : w.blk = ld u.1 ∨ w.blk = ld u.1 + 1 := by rw [hu, ld_idem]; unfold ld; omega
    have hld : ld u.1 = ld w.blk := by rw [hu, ld_idem]
    cases hdd with
    | @commit _ u0 u1 =>
      rcases hcc with h | h
      · obtain ⟨e, i0, h1, h2⟩ := A.signal_done hp hs hd (uu := 0) (jj := 0) (c := .commit) rfl rfl
        rw [← h] at h2
        exact fin (.com hs ha hld h1 h2)
      · obtain ⟨e, i0, h1, h2⟩ := A.signal_done hp hs hd (uu := 1) (jj := 0) (c := .commit) rfl rfl
        rw [← h] at h2
        exact fin (.com hs ha hld h1 h2)

/-- **A barrier of the ring.** -/
theorem wait_goes {q : Bool} {s : Scope} {o : Nat} {v : Val} (h : Halt k d runs G D P ts F' t x i 1 ⟨mb t.1 o, .read (.strong .acquire s) (.wait (.parity q)) v⟩ b) {rc : Rec} (hs : Seen k d runs P ts t i x rc) (ha : x.act = .wait o q s) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 1 := A.rk_halt h
  obtain ⟨w, m, hw, hwt, rfl, rfl, hl⟩ := W.stay_seat hs ha
  have hct : t.1.val = w.blk := hwt.2.1
  have hmem := A.came_mem h.came
  -- the test before the wait is done, and names what set the barrier up
  have hdd := hs.is
  unfold Is at hdd; rw [ha] at hdd
  obtain ⟨v0, hv0⟩ : ∃ v0, (rc.own[0]?).bind (·[0]?) = some (Ev.acc ⟨mb t.1 w.off, .read (.strong .relaxed s) (.test (.parity (odd m))) v0⟩) := by cases hdd; exact ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ := A.ev_of hs hv0
  have hd0 := A.done_before hb h.ev he0 (.inr ⟨rfl, by decide⟩)
  obtain ⟨z0, hz, uz, iz, nz, hez⟩ := W.word_ hw hs ((ev_iff hp ⟨e0, hd0⟩).2 he0) hwt.1 (by rw [hct])
  refine Plan.Rules.parity_answer (m := m) W.rules hH hz (Wd.named _) (fun l => ?_) ⟨t, (t, i), 1, mb t.1 w.off, s, v, h.ev⟩ (fun j hj p hp' => ?_) fun hf => ?_
  · simp only [Exec.In, Exec.fp, h.ev, hez, Ev.fp, hct]
  · -- the phase before is full
    have hph := hwt.1
    have h8 := A.wp8 t
    have hblk : w.blk < 148 := by rw [← hct]; exact A.set.cta t
    have hrange := num_le hmem h8
    have its_ {c c' : Nat} (h : ld c = ld c') : its k c = its k c' := W.its_ld h
    have feas : w.Feas k j := by
      have hst := W.wait_lt hs ha
      cases w <;> simp only [Wd.Wt, Wd.blk, Wd.Feas] at hwt hct ⊢ <;> rw [hct] at hst hrange <;> omega
    obtain ⟨u, y, hy, hat, -, hact⟩ := W.seat_entry (m := j) hw hp' hblk feas
    refine A.seat_done hp hH hb hmin hw hy hat hact ?_
    rw [hr]
    have hyp := hat.1
    have hld := Wd.At.ld hw hat
    have hit : its k u.1 = its k w.blk := its_ hld
    unfold tau; rw [hyp, hph]; simp only [one_ne_zero, ↓reduceIte]
    cases w with
    | full L s =>
      simp only [Wd.Wt, Wd.At, Wd.Ok] at hwt hat hw
      obtain ⟨-, -, h1, m', h2, h3⟩ := hwt
      obtain ⟨-, -, h4⟩ := hat
      have h5 : (wp u = 0 ∧ y.n / 64 = 8 * j + s ∧ y.n % 64 ≤ 14) ∨ (wp u = 2 ∧ y.n / 64 = 8 * j + s ∧ y.n % 64 = 14) := by rcases h4 with h4 | h4 | ⟨_, _, h4⟩ <;> omega
      clear h4
      rcases h5 with h5 | h5 <;> simp only [h1, h5.1, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero] <;> simp <;> omega
    | sf c s =>
      simp only [Wd.Wt, Wd.At, Wd.Ok] at hwt hat hw
      obtain ⟨-, -, h1, m', h2, h3⟩ := hwt
      obtain ⟨-, -, h4, h5⟩ := hat
      have h5 : y.n / 64 = 8 * j + s ∧ y.n % 64 ≤ 4 := by rcases h5 with h5 | ⟨_, _, h5⟩ <;> omega
      simp only [h1, h4]; simp; omega
    | empty c s =>
      simp only [Wd.Wt, Wd.At, Wd.Ok] at hwt hat hw
      obtain ⟨-, -, h1, h3⟩ := hwt
      obtain ⟨-, -, h4, -, h5, -⟩ := hat
      simp only [h1, h4]; simp; omega
    | tfull c a =>
      simp only [Wd.Wt, Wd.At, Wd.Ok] at hwt hat hw
      obtain ⟨-, -, h1, m', h2, h3⟩ := hwt
      obtain ⟨-, -, h4, -, h5, -⟩ := hat
      rw [ite_eq_left (show wp u ≤ 2 by omega), ite_eq_right (show ¬wp t ≤ 2 by omega), ite_eq_right (show ¬wp u = 0 by omega), ite_eq_left h4]
      omega
    | tempty L a =>
      simp only [Wd.Wt, Wd.At, Wd.Ok] at hwt hat hw
      obtain ⟨-, h0, h1, h3⟩ := hwt
      obtain ⟨-, -, h4, h5, -⟩ := hat
      rw [ite_eq_right (show ¬wp u ≤ 2 by omega), ite_eq_left (show wp t ≤ 2 by omega), ite_eq_right (show ¬wp t = 0 by omega), ite_eq_left h1]
      rcases h3 with h3 | h3 <;> omega
  · -- the next phase is not, or this thread would have gone on
    obtain ⟨x', i', j', y', e', h1, h2, h3⟩ := W.gone hw hwt hmem hl hf
    exact A.not_past hp hH h h1 h2 h3
end Hang
end Lachesis.MoeGemmSecond
