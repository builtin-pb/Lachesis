import Kernels.SparseAttention.Setup
import Proofs.Kit.Protocol.Prefix
import Proofs.Kit.Safety

/-!

Adapted from Kernels.GatedDelta.History for the sparse launch.
# One view of the events, including a stalled prefix

A thread can issue effects past a failure. Its path therefore records
`Next` until the point at which the proof has excluded failure. At a
stall the admitted execution contains the earlier stages of any of its
thread events, but need not contain all the records on the path.
-/

namespace Lachesis.SparseAttention
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- The states of a thread before each of its records. -/
structure Tape (t : Thread k) (e : Env Nat Loc) (rs : List Rec) (st : Nat → TState Nat) : Prop where
  zero : st 0 = e.start
  next : ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))

theorem tape_of {e : Env Nat Loc} : ∀ {rs : List Rec} {s z : TState Nat}, Issues e s rs z → ∃ st : Nat → TState Nat, st 0 = s ∧ ∀ {i r}, rs[i]? = some r → Next e (st i) r (st (i + 1))
  | [], s, _, _ => ⟨fun _ => s, rfl, fun h => by simp at h⟩
  | r :: rs, s, z, ⟨s', h1, h2⟩ => by
    obtain ⟨st, h3, h4⟩ := tape_of h2
    refine ⟨fun i => match i with | 0 => s | i + 1 => st i, rfl, fun {i r'} hr => ?_⟩
    cases i with
    | zero => cases hr; show Next e s r (st 0); rw [h3]; exact h1
    | succ i => exact h4 hr

structure History (k : KLaunch) (d : KDecoded) where
  setup : Setup k d
  runs : Thread k → List Rec
  issued : (k.prog d).Issued runs
  st : Thread k → Nat → TState Nat
  st_tape : ∀ t, Tape t (env k d t) (runs t) (st t)
  E : Type
  X : Exec (ids (Thread k) Nat Nat Loc) E
  graph : (k.prog d).ExecutesUpTo runs X
  ok : X.Admitted
  initial : ∀ l, ∃ a, X.ev a = .init l ((k.prog d).init l)
  earlier : ∀ {e t i p y}, X.ev e = .own t (t,i) p y →
    ∀ {m n j z}, m < i ∨ m = i ∧ n < p → ownAt runs t m n j = some z →
      ∃ a, X.ev a = .own t (t,m) n z
  /-- With one event of a record that waits for nothing it has all the thread's own events there. -/
  rest : ∀ {e t i p y}, X.ev e = .own t (t,i) p y →
    (∀ {n j a}, ownAt runs t i n j = some (.acc a) → a.op.blocks = false) →
      ∀ {n j z}, ownAt runs t i n j = some z → ∃ a, X.ev a = .own t (t,i) n z
  /-- With one event of a record it has all that the record's units do. -/
  units : ∀ {e t n j y}, X.ev e = .own t (t,n) j y → ∀ {r : Rec} {u i : Nat}
    {b : Access Loc Nat .unit} {x : Ev Loc},
    (runs t)[n]? = some r → (r.unit[u]?).bind (·[i]?) = some b → ownAt runs t n 0 u = some x →
      ∃ (a s : E) (c : Access Loc E .unit), X.ev a = .unit s c ∧ X.ev s = .own t (t,n) 0 x ∧
        ∃ name : E → Name (Thread k) Loc,
          (⟨c.fp, c.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp, b.op.mapR (.unit t n u)⟩
  /-- It has all that the threads issued, or it is what is done where all wait, and no line of that failed. -/
  whole : (∀ {t i p j z}, ownAt runs t i p j = some z → ∃ e, X.ev e = .own t (t,i) p z) ∨
    ∀ {e t q p}, X.ev e ≠ .own t q p .fail

namespace History
theorem taped {runs} (hi : (k.prog d).Issued runs) (t : Thread k) : ∃ st, Tape t (env k d t) (runs t) st :=
  let ⟨_, hz⟩ := hi.1 t
  let ⟨st, h1, h2⟩ := tape_of hz
  ⟨st, h1, h2⟩

noncomputable def of {runs E} {X : Exec _ E} (h : Setup k d)
    (hi : (k.prog d).Issued runs) (he : (k.prog d).Executes runs X) (hx : X.Admitted) :
    History k d :=
  ⟨h, runs, hi, fun t => (taped hi t).choose, fun t => (taped hi t).choose_spec, E, X, he.upTo, hx, he.initial, fun _ _ _ _ _ _ hm => he.own_event hm,
    fun _ _ _ _ _ hz => he.own_event hz, fun _ _ _ _ _ _ hr hb hx => he.unit_event hr hb hx, .inl fun hm => he.own_event hm⟩

noncomputable def done {runs E} {G : Exec _ E} {D : E → Prop} {R : Nat → Prop}
    {X : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (h : Setup k d)
    (hi : (k.prog d).Runs runs) (he : (k.prog d).Executes runs G)
    (hang : G.HangAt D R) (clean : ∀ e t q p, D e → G.ev e ≠ .own t q p .fail) (hp : G.RestrictsTo D X) (hx : X.Admitted) :
    History k d := by
  classical
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨h, runs, hi.issued, fun t => (taped hi.issued t).choose, fun t => (taped hi.issued t).choose_spec, _, X, he.performs bef hp, hx, ?_, ?_, ?_, ?_, .inr fun {e _ _ _} h => clean e.val _ _ _ e.property (hp.own_iff.mp h)⟩
  · intro l
    obtain ⟨a, ha⟩ := he.initial l
    exact ⟨⟨a, hang.1 _ ⟨_, _, ha⟩⟩, hp.init ha⟩
  · intro e t i p y hy m n j z hlt hz
    obtain ⟨a, ha⟩ := he.own_event hz
    have hd := bef a e.val e.property (he.upTo.order ha (hp.own_iff.mp hy) hlt)
    exact ⟨⟨a, hd⟩, hp.own_iff.mpr ha⟩
  · intro e t i p y hy calm n j z hz
    have hy := hp.own_iff.mp hy
    obtain ⟨a, ha⟩ := he.own_event hz
    refine ⟨⟨a, ?_⟩, hp.own_iff.mpr ha⟩
    by_contra hn
    obtain ⟨w, ⟨hw, hb, front⟩, hwa⟩ := hang.held a ⟨_, _, _, _, ha⟩ hn
    have late : ¬G.po w e.val := fun h => hw (bef w e.val e.property h)
    obtain ⟨q, m, x, hx, hq⟩ : ∃ q m x, G.ev w = .own t (t,q) m x ∧ (q < i ∨ q = i) := by
      rcases hwa with rfl | ⟨_, _, _, _, _, _, _, hv, ha', lt⟩
      · exact ⟨_, _, _, ha, .inr rfl⟩
      · rw [ha] at ha'; cases ha'
        obtain ⟨_, _, _, hn, ro, _⟩ := he.upTo
        obtain ⟨_, _, rfl, -⟩ := Prog.own_name hn hv
        rw [ro] at lt
        exact ⟨_, _, _, hv, lt.imp (·.2) fun h => (Prod.mk.inj h.1).2⟩
    rcases hq with lt | rfl
    · exact late (he.upTo.order hx hy (.inl lt))
    obtain ⟨_, _, _, hn, _⟩ := he.upTo
    obtain ⟨_, _, h1, -, h2⟩ := Prog.own_name hn hx
    cases h1
    cases x <;> simp [Exec.blocks, Exec.acc?, hx] at hb
    rw [calm h2] at hb; cases hb
  intro e t n j y hy r u i b x hr hb hx
  obtain ⟨a, s, c, ha, hs, name, hc⟩ := he.unit_event hr hb hx
  have hy := hp.own_iff.mp hy
  have ds : D s := by
    by_contra hn
    obtain ⟨w, hw, hws⟩ := hang.held s ⟨_, _, _, _, hs⟩ hn
    obtain ⟨op, ho⟩ := he.issuer (fun t => (hi.1 t).imp fun _ h => h) a s (by simp [Exec.issueOf, ha])
    rcases hws with rfl | hws
    · have hb := hw.2.1
      cases x <;> simp [Exec.asyncOp, Exec.blocks, Exec.acc?, hs] at ho hb
    · refine hw.1 (bef w e.val e.property ?_)
      obtain ⟨_, _, _, _, _, _, _, q, qs, lt⟩ := id hws
      rw [hs] at qs
      cases qs
      exact ⟨_, _, _, _, _, _, _, q, hy, lt.elim .inl fun h => absurd h.2 (Nat.not_lt_zero _)⟩
  have da : D a := hang.2.2.1 a s ds (by simp [Exec.issueOf, ha])
  have g := hp.1 ⟨a, da⟩
  rw [ha] at g
  cases hv : X.ev ⟨a, da⟩ with
  | init l v => rw [hv] at g; cases g
  | own t r k e => rw [hv] at g; cases g
  | unit s' c' =>
    rw [hv] at g
    simp only [Event.mapE, Event.unit.injEq] at g
    obtain ⟨rfl, rfl⟩ := g
    refine ⟨⟨a, da⟩, s', c', hv, hp.own hs, fun q => name q.1, ?_⟩
    rw [← hc]; simp only [Op.mapR_mapR]; rfl

variable (H : History k d)

/-- The execution has all that thread `t` issued itself, up to its record `i` and with it. -/
def Here (t : Thread k) (i : Nat) : Prop :=
  ∀ j ≤ i, ∀ {p q z}, ownAt H.runs t j p q = some z → ∃ e, H.X.ev e = .own t (t,j) p z

variable {H} in
theorem Here.mono {t i j} (h : H.Here t i) (le : j ≤ i) : H.Here t j :=
  fun m hm => h m (hm.trans le)

variable {H} in
theorem Here.all (he : (k.prog d).Executes H.runs H.X) (t i) : H.Here t i :=
  fun _ _ _ _ _ hz => he.own_event hz

theorem barrierPrefix : Exec.Protocol.Prefix (k.prog d) H.runs H.X :=
  ⟨H.graph, H.initial, fun he _ => H.earlier he⟩

theorem own {e : H.E} {t q n x} (he : H.X.ev e = .own t q n x) :
    ∃ i j, q = (t, i) ∧ ownAt H.runs t i n j = some x := by
  obtain ⟨_, _, _, hn, _⟩ := H.graph
  obtain ⟨i, j, rfl, _, hm⟩ := Prog.own_name hn he
  exact ⟨i, j, rfl, hm⟩

theorem po {a b : H.E} {t i m p n x y}
    (ha : H.X.ev a = .own t (t,i) p x) (hb : H.X.ev b = .own t (t,m) n y)
    (lt : i < m ∨ i = m ∧ p < n) : H.X.po a b := H.graph.order ha hb lt

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.done
