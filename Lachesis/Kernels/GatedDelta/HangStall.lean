import Kernels.GatedDelta.WordsBar
import Proofs.Kit.Warp.Idle

/-! # A stalled execution of the kernel

What is done of it is a history. Every thread has reached its path's end
or stands at a record in which a wait has not returned. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded}

structure Stall (k : KLaunch) (d : KDecoded) where
  setup : Setup k d
  runs : Thread k → List Rec
  E : Type
  G : Exec (ids (Thread k) Nat Nat Loc) E
  D : E → Prop
  X : Exec (ids (Thread k) Nat Nat Loc) {e // D e}
  issued : (k.prog d).Runs runs
  ex : (k.prog d).Executes runs G
  hang : G.HangAt D
  clean : ∀ e t q p, D e → G.ev e ≠ .own t q p .fail
  sub : G.RestrictsTo D X
  ok : X.Admitted
  blocked : ∀ b, G.WaitsAt D b → G.Blocked D X b
  ends : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ ((∀ e, G.thOf e = some t → D e) → ∀ r y, ¬Valid (env k d t) s r y)

theorem Stall.of_hangs (h : Setup k d) (hangs : (k.prog d).Hangs) : Nonempty (Stall k d) := by
  obtain ⟨runs, hsched, E, G, D, _, he, hh, calm, hend⟩ := hangs
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  obtain ⟨X, sub, ok, blocked⟩ := hh.2.2.2.2
  refine ⟨⟨h, runs, E, G, D, X, hr, he, hh, calm, sub, ok, fun b hb => blocked b hb trivial, fun t => ?_⟩⟩
  obtain ⟨s, run, fin⟩ := hend t
  refine ⟨s, run, fun all => (fin all).resolve_right ?_⟩
  rintro ⟨e, t', q, r, -, he', -⟩
  exact he.noCancel (fun t => h.noCancel t) hr.1 _ _ _ _ he'

namespace Stall
variable (S : Stall k d)

@[reducible] noncomputable def H : History k d := History.done S.setup S.issued S.ex S.hang S.clean S.sub S.ok

theorem ev_iff {a : S.H.E} {t : Thread k} {q : Thread k × Nat} {p : Nat} {y : Ev Loc} : S.H.X.ev a = .own t q p y ↔ S.G.ev a.1 = .own t q p y := S.sub.own_iff

/-- A thread's event that is not among what is done. -/
theorem missing {t : Thread k} {i p j : Nat} {y : Ev Loc} (hy : ownAt S.runs t i p j = some y) (no : ¬∃ a, S.H.X.ev a = .own t (t, i) p y) :
    ∃ e, S.G.ev e = .own t (t, i) p y ∧ ¬S.D e := by
  obtain ⟨e, he⟩ := S.ex.own_event hy
  exact ⟨e, he, fun hd => no ⟨⟨e, hd⟩, S.ev_iff.2 he⟩⟩

variable {S}
variable {P : Paths k d} {h : ∀ t, P.Halt S.H t} {bs : Nat → Nat → List Beat} (L : Paths.Ledger h bs)

/-- Thread `t` waits at the event `b`, stage `p` of the record at which its path has come to a stop. -/
structure Stuck (t : Thread k) (x : Tree.Item) (p j : Nat) (y : Access Loc Empty .thread) (b : S.E) : Prop where
  waits : S.G.WaitsAt S.D b
  ev : S.G.ev b = .own t (t, (h t).pre.length) p (.acc y)
  blocks : y.op.blocks = true
  at_ : L.At t (h t).pre.length x
  own : (x.recd.own[p]?).bind (·[j]?) = some (.acc y)
  last : ∃ next, (h t).last = .ask x.act next

/-- A record has at most one wait at each of its stages. -/
theorem _root_.Lachesis.GatedDelta.Paths.Ledger.At.wait_one {t : Thread k} {i p j j' : Nat} {x : Tree.Item} {y y' : Access Loc Empty .thread} {H : History k d} {h : ∀ t, P.Halt H t} {L : Paths.Ledger h bs} (hx : L.At t i x)
    (hy : (x.recd.own[p]?).bind (·[j]?) = some (.acc y)) (b : y.op.blocks = true) (hy' : (x.recd.own[p]?).bind (·[j']?) = some (.acc y')) (b' : y'.op.blocks = true) : j = j' := by
  have single {s : List (Ev Loc)} (hs : x.recd.own[p]? = some s) (one : s.length ≤ 1) : j = j' := by
    rw [hs] at hy hy'
    have := (List.getElem?_eq_some_iff.1 hy).1; have := (List.getElem?_eq_some_iff.1 hy').1; omega
  obtain ⟨s, hs, -⟩ := Option.bind_eq_some_iff.1 hy
  have flat {xs : List (List (Ev Loc))} (e : x.recd.own = xs) (one : ∀ s ∈ xs, s.length ≤ 1) : j = j' := single hs (one _ (e ▸ List.mem_of_getElem? hs))
  by_cases one : x.act.meets = 1
  · rcases hx.special L one with ⟨b, sp⟩ | ⟨bs', -, -, g⟩
    · obtain ⟨pc, arg, v, -, e⟩ := sp.recd
      rcases p with _ | p
      · rw [e] at hy
        rcases j with _ | _ | j <;> simp [Tree.met] at hy
        subst hy; simp [_root_.Lachesis.Op.blocks] at b
      rcases p with _ | p
      · refine single hs ?_
        rw [e] at hs; simp [Tree.met] at hs; subst hs; simp
      rw [e] at hy hs
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
      have mem := List.mem_flatten.2 ⟨st, List.mem_of_getElem? (show (b.tail t x.m x.told v)[p]? = some st from h1), List.mem_of_getElem? h2⟩
      have hs' := List.mem_of_getElem? (show (b.tail t x.m x.told v)[p]? = some s from hs)
      refine single (by rw [e]; exact hs) ?_
      revert hs' mem
      cases b with
      | free =>
        simp only [Beat.tail]
        split <;> simp
        rintro (rfl | rfl) <;> cases ‹_ = true›
      | _ =>
        simp only [Beat.tail, barEvs, Tree.allocTail] <;> try split
        all_goals simp
        all_goals intro _
        all_goals try (rintro (rfl | rfl) <;> rfl)
        all_goals try (rintro (rfl | rfl | rfl | rfl | rfl) <;> rfl)
        all_goals try (rintro rfl; rfl)
    · obtain ⟨n, -, -, -, all⟩ := g.comes hx.does (.inr ⟨y, by
        obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
        exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩, b⟩)
      have h1 := (all hy b).resolve_right fun c => c.2 rfl
      have h2 := (all hy' b').resolve_right fun c => c.2 rfl
      omega
  have D := hx.does
  have K := hx.keeps
  generalize x.act = a at D K one
  generalize L.due t i = s, L.due t (i+1) = s' at K
  cases K with
  | quiet q =>
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
    have := Mild.quick ((q.2.2 D).1 _ (List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩))
    rw [b] at this; cases this
  | meet g => exact (one g.one).elim
  | start => exact (one rfl).elim
  | fence | init | wait | handle => obtain ⟨_, e, -⟩ := D; exact flat (congrArg StepOut.own (show x.recd = _ from e)) (by simp)
  | arrive g _ _ _ =>
    have G := g.2.2 D
    split at G
    · obtain ⟨_, e⟩ := G; exact flat (congrArg StepOut.own e) (by simp)
    · obtain ⟨_, _, e, -⟩ := G; exact flat e (by simp)

include L in
/-- An event of the stall at which a thread would wait is done if the record is. -/
theorem waited {t : Thread k} {i p : Nat} {y : Access Loc Empty .thread} {b : S.E} (ev : S.G.ev b = .own t (t, i) p (.acc y)) (blocks : y.op.blocks = true)
    (lt : i < (h t).pre.length) : S.D b := by
  obtain ⟨name, inj, -, hn, -⟩ := id S.ex.upTo
  obtain ⟨i', j, e, hj, hy⟩ := Prog.own_name hn ev
  obtain rfl := (Prod.mk.inj e).2
  obtain ⟨a, ha⟩ := (h t).here i lt i le_rfl hy
  obtain ⟨i', j', e, hj', hy'⟩ := Prog.own_name hn (S.ev_iff.1 ha)
  obtain rfl := (Prod.mk.inj e).2
  obtain ⟨r, hr, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨r', hr', hy'⟩ := Option.bind_eq_some_iff.1 hy'
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  have : b = a.1 := by
    refine inj (hj.trans (Eq.trans ?_ hj'.symm))
    rcases L.whole lt with ⟨tag, -⟩ | ⟨x, hx, -⟩
    · rcases L.step hr lt.le with ⟨-, -, rfl, -⟩ | ⟨x, -, -, -, -, ⟨-, tag', -⟩ | ⟨e, -⟩⟩
      · simp at hy
      · rw [tag] at tag'; cases tag'
      · omega
    obtain rfl := Option.some.inj (hr.symm.trans hx.runs)
    rw [hx.wait_one hy blocks hy' blocks]
  rw [this]; exact a.2

include L in
/-- A path of each thread that has reached its end or stopped at a record. -/
theorem halted (hc : P.Checked S.H) (t : Thread k) : ∃ hl : P.Halt S.H t, hl.last = .done ∨ hl.post ≠ [] := by
  by_cases no : (h t).post = []
  swap
  · exact ⟨h t, .inr no⟩
  have front {i p : Nat} {z} (hz : ∃ q, ownAt S.runs t i p q = some z) : i < (h t).pre.length := by
    obtain ⟨_, hz⟩ := hz
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 hz
    have := (List.getElem?_eq_some_iff.1 (show (S.H.runs t)[i]? = _ from hr)).1
    rwa [(h t).runs, no, List.append_nil] at this
  have all : ∀ i, S.H.Here t i := fun i j _ p q z hz => (h t).here j (front ⟨q, hz⟩) j le_rfl hz
  obtain ⟨s, run, fin⟩ := S.ends t
  have fin := fin (S.hang.done_if_no_wait fun b hb ht => by
    obtain ⟨t', q, p, y, ev⟩ := hb.thread
    obtain rfl : t' = t := by simpa [Exec.thOf, ev] using ht
    have bl := hb.2.1
    cases y with
    | acc y =>
      obtain ⟨_, _, _, hn, _⟩ := id S.ex.upTo
      obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn ev
      exact hb.1 (waited L ev (by simpa [Exec.blocks, Exec.acc?, ev] using bl) (front ⟨j, hj⟩))
    | _ => simp [Exec.blocks, Exec.acc?, ev] at bl)
  obtain ⟨pre, post, tags, m, q, eq, len, p, count, stop⟩ := counted_run (P.walk S.setup t) run
  rw [show (env k d t).start.meets = 0 from rfl, Nat.zero_add] at count
  rcases stop with ⟨rfl, more⟩ | ⟨_, r, tail, tg, rfl, a, next, x, rfl, rfl, atNode, bad⟩
  · rw [List.append_nil] at eq
    rcases more with ⟨r, y, hv⟩ | done
    · exact (fin r y hv).elim
    · exact ⟨⟨pre, [], by rw [List.append_nil]; exact eq, tags, m, q, p, len, fun i _ => all i, .inl ⟨rfl, s, eq ▸ run, .inr done⟩⟩, .inl done.1⟩
  · exact (bad (hc eq (all _) p count atNode)).elim

/-- A thread is at its path's end, or stuck. -/
theorem stop (t : Thread k) (fin : (h t).last = .done ∨ (h t).post ≠ []) : (h t).last = .done ∨ ∃ x p j y b, Stuck L t x p j y b := by
  refine fin.imp_right fun more => ?_
  rcases (h t).stop with ⟨no, -⟩ | ⟨r, rest, a, next, x, hp, hq, hx, out⟩
  · exact (more no).elim
  have hr : (S.runs t)[(h t).pre.length]? = some r := by
    change (S.H.runs t)[_]? = _
    rw [(h t).runs, hp, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  obtain ⟨i, le, p, j, z, hz, no⟩ : ∃ i ≤ (h t).pre.length, ∃ p j z, ownAt S.runs t i p j = some z ∧ ¬∃ a, S.H.X.ev a = .own t (t, i) p z := by
    by_contra all; push Not at all; exact out fun i hi p q z hz => all i hi p q z hz
  obtain rfl : i = (h t).pre.length := by
    by_contra ne
    exact no ((h t).here i (by omega) i le_rfl hz)
  obtain ⟨e, he, hd⟩ := S.missing hz no
  obtain ⟨b, hb, hbe⟩ := S.hang.held e ⟨_, _, _, _, he⟩ hd
  obtain ⟨t', q, p', y, ev⟩ := hb.thread
  obtain ⟨_, _, _, hn, ro, _⟩ := id S.ex.upTo
  obtain ⟨i, j', rfl, -, hj⟩ := Prog.own_name hn ev
  obtain ⟨rfl, le⟩ : t' = t ∧ i ≤ (h t).pre.length := by
    rcases hbe with rfl | ⟨_, _, _, _, _, _, _, hv, ha', lt⟩
    · have := he.symm.trans ev; simp only [Event.own.injEq, Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.1.2.symm.le⟩
    · rw [he] at ha'; rw [ev] at hv; cases ha'; cases hv
      rw [ro] at lt
      exact ⟨rfl, by rcases lt with lt | lt; exacts [lt.2.le, (Prod.mk.inj lt.1).2.le]⟩
  have bl := hb.2.1
  cases y with
  | acc y =>
    have bl : y.op.blocks = true := by simpa [Exec.blocks, Exec.acc?, ev] using bl
    obtain rfl : i = (h t').pre.length := by
      by_contra ne; exact hb.1 (waited L ev bl (by omega))
    obtain ⟨r', hr', hy⟩ := Option.bind_eq_some_iff.1 hj
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rcases L.step hr le_rfl with ⟨lt, -⟩ | ⟨x, rfl, eff, keep, cnt, ⟨lt, -⟩ | ⟨-, here, last⟩⟩
    · omega
    · omega
    refine ⟨x, p', j', y, b, hb, ev, bl, ⟨hr, ⟨x.pick, eff, .inr ⟨y, ?_, bl⟩⟩, keep, cnt, le_rfl, fun c => (here c).elim⟩, hy, last⟩
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hy
    exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  | _ => simp [Exec.blocks, Exec.acc?, ev] at bl

end Stall
end Lachesis.GatedDelta
