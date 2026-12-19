import Proofs.Kit.RealUnit
import Proofs.Kit.Gen
import Mathlib.Data.Fintype.Prod

/-!
# Kernel proofs: an execution of runs from a rank

The realizability half of a kernel's theorem. `Real.X` is one execution of runs for each rank `ρ` of their events: its
events are every location's initial value and every event the records hold, a thread's and its units', named by
position (`Node`, `Good`); a unit's event names its issue and a copy's source by their positions (`ev`). Its coherence
is the rank order of overlapping writes, and it reads each byte from the write of it ranked last before the read
(`Gen.Latest`). It executes runs whose records are closed (`executes`, `Rec.Closed`: every unit's issue and every copy's source
is an event of the record), as every record that starts no unit is. It is
`Real.On` of all the events: `On` is the execution of any events chosen among them (`ι`), naming a unit's issue and a
copy's source among the chosen (`pick`), such as a hang's events done (`Exec.HangAt`'s `RestrictsTo`, `performs`; a wait
fails on its word's last write done, `waits_fail`). It is admitted (`On.admitted`, `admitted`: a step-by-step run, `Gen.Seq`,
through `Ranked.admitted`) where the chosen events hold every initial value, the rank puts those first, tells overlapping
events apart, follows program order and the orders among units' events (`UnitOrder`: an issue before its unit's events,
a copy after its source, an MMA result after its reads, pipelined pairs, an access before its completion), no event
is a `fence.sc`, every blocking read answers (`Exec.WaitsSatisfied`) and every read, a unit's included, returns what its
sources wrote (`Exec.Returns`). An event is its name's (`node`, `unit_node`), a thread's events are its names'
(`same_thread`), and an observation's source writes what its reader reads (`obs_in`).

**The rank** is the kernel's choice, by default the threads in turn (`rk`). Every kernel's is a rank by a key
(`keyRank κ σ`): a thread's event by its key `κ` (a function of its position), then its thread's place in an order of
the threads `σ`, then its position (`posN`: record, stage, index, one radix for all threads, `M`, `S`); a unit's event
by its issue's key and thread, right after its issue and before anything after it: its reads, then a bulk reduction's
elements, then its writes and copies, then its signal (`tier`), each by position. It tells all events apart whatever
the key (`keyRank_ne`), and where the key never falls along a thread (`Mono`) it follows program order (`keyRank_po`)
and the orders among units' events (`keyRank_units_of_map` for any selection preserving events and references).
Two thread events compare by key, thread, position (`keyRank_lt`). A kernel whose threads
wait for each other keys each wait after what it waits for (a record's round, a reader's records past the writer's),
and lines up the stages of records that meet (a barrier's) under one key, `σ` ordering the arrivals. Of its own reads a kernel
proves `Returns`, by `rf_init` where a byte's only write before the read is its initial value, by `rf_eq` where a
write of it ranks last before the read, and by `returns_last` (through `returns_all`) where one write of the read's
footprint ranks last before it (`returns_prior` for a read-modify-write, weighing only the writes before it).
-/

namespace Lachesis.Real

open Lachesis Lachesis.Exec Lachesis.Ranked Classical

set_option linter.unusedSectionVars false

variable {Th Cta Clu L R : Type} [DecidableEq Th] [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))

/-- The names of the runs' events: every location's initial value and every event the records hold, a thread's and
its units'. -/
def Good : Name Th L → Prop
  | .init _ => True
  | .own t i k j => (ownAt runs t i k j).isSome
  | .unit t i u j => (unitAt runs t i u j).isSome

/-- The execution's events. -/
abbrev Node : Type := {n : Name Th L // Good runs n}

/-- Each event, read off the runs, as an event of an execution whose events `β` names: a unit's event names its issue
and a copy its source by their positions. -/
def ev {E : Type} (β : Name Th L → E) : Node runs → Event (ids Th Cta Clu L) E
  | ⟨.init l, _⟩ => .init l (P.init l)
  | ⟨.own t i k j, h⟩ => .own t (t, i) k ((ownAt runs t i k j).get h)
  | ⟨.unit t i u j, h⟩ => .unit (β (.own t i 0 u))
    ⟨((unitAt runs t i u j).get h).fp, ((unitAt runs t i u j).get h).op.mapR fun s => β (.unit t i u s)⟩

/-- The event among those `ι` chooses that is named `n`; `e` itself where none is (never, where the chosen events hold
every issue and source their units' events name). -/
noncomputable def pick {E : Type} (ι : E → Node runs) (e : E) (n : Name Th L) : E :=
  if h : ∃ e', (ι e').1 = n then Classical.choose h else e

/-- A bound on every thread's records, its records' stages and units, and their events. -/
noncomputable def M : Nat :=
  1 + ((Finset.univ : Finset Th).toList.map fun t =>
    ((runs t).map fun r => 1 + r.own.length + r.unit.length + r.size).sum).sum

/-- A unit's event's tier among its unit's events (`Ranked`'s orders within a unit): its reads, then a bulk
reduction's elements, then its writes and copies, then its signal. -/
def tier {L' R' : Type} (b : Access L' R' .unit) : Nat := match b.op with
  | .read .. => 0
  | .rmw _ u _ _ => if u.obj then 3 else 1
  | .write .. | .copy .. => 2

theorem tier_mapR {L' R' R'' : Type} (f : R' → R'') (b : Access L' R' .unit) :
    tier ⟨b.fp, b.op.mapR f⟩ = tier b := by
  obtain ⟨fp, o⟩ := b; cases o <;> rfl

theorem tier_lt {L' R' : Type} (b : Access L' R' .unit) : tier b < 4 := by
  obtain ⟨fp, o⟩ := b; cases o <;> simp only [tier] <;> (try split_ifs) <;> omega

/-- The radix of the digit past a position: 0 for a thread's own event; for a unit's event, past its issue, its tier
then its position. -/
noncomputable def S : Nat := 1 + 4 * M runs

/-- **A position's number** in its thread: its record `i`, stage `k` (a unit's event's: 0), index `j` (a unit's
event's: its unit's), then the digit `r` past it (`S`). -/
noncomputable def posN (i k j r : Nat) : Nat := ((i * M runs + k) * M runs + j) * S runs + r

/-- A bound above every position's number. -/
noncomputable def N : Nat := M runs * M runs * M runs * S runs

/-- **The rank by a key** `κ` of each position: the initial values first; a thread's event by its key, then its
thread's place in the order `σ`, then its position; a unit's event by its issue's key, thread and position, right past
the issue by tier and position. -/
noncomputable def keyRank (κ : Th → Nat → Nat → Nat → Nat) (σ : Th → Fin (Fintype.card Th)) : Name Th L → Nat
  | .init _ => 0
  | .own t i k j => 1 + ((κ t i k j * Fintype.card Th + σ t) * N runs + posN runs i k j 0)
  | .unit t i u j => 1 + ((κ t i 0 u * Fintype.card Th + σ t) * N runs +
      posN runs i 0 u (1 + (unitAt runs t i u j).elim 0 tier * M runs + j))

/-- **A key that never falls along a thread**: of two of a thread's events, the earlier record or stage has a key no
greater (`keyRank_po`). -/
def Mono (κ : Th → Nat → Nat → Nat → Nat) : Prop :=
  ∀ t i k j i' k' j' x x', ownAt runs t i k j = some x → ownAt runs t i' k' j' = some x' →
    (i < i' ∨ (i = i' ∧ k < k')) → κ t i k j ≤ κ t i' k' j'

section Of

variable {E : Type} (ι : E → Node runs)

/-- The execution of the events `ι` names, before its reads-from and coherence. -/
noncomputable def G0 : Exec (ids Th Cta Clu L) E :=
  { ev := fun e => ev P runs (pick runs ι e) (ι e), ro := fun a b => a.1 = b.1 ∧ a.2 < b.2, rf := fun _ _ _ => False,
    co := fun _ _ => False, sc := fun _ _ => False, cta := P.cta, clu := P.clu, space := P.space, home := P.home,
    answer := P.answer }

/-- Coherence at the rank `ρ`: the rank order of overlapping writes. -/
def co (ρ : E → Nat) (a b : E) : Prop :=
  (G0 P runs ι).Writes a ∧ (G0 P runs ι).Writes b ∧ (G0 P runs ι).Overlap a b ∧ ρ a < ρ b

/-- **The execution of the events `ι` names** at a rank `ρ` of them: all of the runs' events (`X`), or those done of a
hang (`Exec.HangAt`'s execution of the events done, `Subtype.val`); each byte a read reads is from the write of it ranked
last before the read (`Gen.Latest`). -/
noncomputable def On (ρ : E → Nat) : Exec (ids Th Cta Clu L) E :=
  { G0 P runs ι with rf := Gen.Latest (G0 P runs ι) ρ, co := co P runs ι ρ }

end Of

/-- **The threads in turn**: `keyRank` at one key, the threads in an enumeration of them. -/
noncomputable def rk (e : Node runs) : Nat := keyRank runs (fun _ _ _ _ => 0) (Fintype.equivFin Th) e.1

/-- **The execution** at the rank `ρ`, by default the threads in turn. -/
noncomputable def X (ρ : Node runs → Nat := rk runs) : Exec (ids Th Cta Clu L) (Node runs) := On P runs (fun e => e) ρ

/-- The orders among units' events. Clear reads-from in `Dep` to keep just
the dependencies of copies, MMA results and map reads. `UnitOrder.dep` adds the
independently chosen read sources. Completions use the actual execution. -/
def UnitOrder {I : Ids} {E : Type} (G : Exec I E) (a b : E) : Prop :=
  G.issueOf b = some a ∨ { G with rf := fun _ _ _ => False }.Dep a b ∨ G.Pipe a b ∨ G.CompletedBy a b

/-- With no unit's event there is no such order. -/
theorem UnitOrder.none {I : Ids} {E : Type} {G : Exec I E} (hu : ∀ e i b, G.ev e ≠ .unit i b) {a b : E} :
    ¬UnitOrder G a b := by
  rintro (h | (⟨i, fp, h⟩ | ⟨-, i, _, _, _, _, _, _, -, h⟩ | ⟨⟨i, h, -⟩, -⟩ | ⟨l, h⟩) | ⟨i, j, c, c', ⟨h, -⟩, -⟩ | h)
  · rw [Decided.unitOf_none hu] at h; cases h
  · exact hu b i _ h
  · exact hu b i _ h
  · change G.issueOf a = some i at h
    rw [Decided.unitOf_none hu] at h; cases h
  · exact h
  · rw [Decided.unitOf_none hu] at h; cases h
  · exact Decided.not_access hu a h.edge

/-- All dependencies follow the rank once a read takes an earlier write. -/
theorem UnitOrder.dep {I : Ids} {E : Type} {G : Exec I E} {σ : E → Nat}
    (hU : ∀ a b, UnitOrder G a b → σ a < σ b) (hr : ∀ a l b, G.rf a l b → σ a < σ b) :
    ∀ a b, G.Dep a b → σ a < σ b := by
  rintro a b (h | h | h | ⟨l, h⟩)
  · exact hU a b (.inr (.inl (.inl h)))
  · exact hU a b (.inr (.inl (.inr (.inl h))))
  · exact hU a b (.inr (.inl (.inr (.inr (.inl h)))))
  · exact hr a l b h

variable {P runs} {ρ : Node runs → Nat}

/-! ## Events -/

/-- The chosen event of a name `n` some chosen event has, where `ι` tells names apart. -/
theorem pick_eq {E : Type} {ι : E → Node runs} (hι : ∀ a b, (ι a).1 = (ι b).1 → a = b) {e e' : E} {n : Name Th L}
    (h : (ι e').1 = n) : pick runs ι e n = e' := by
  have hex : ∃ e', (ι e').1 = n := ⟨e', h⟩
  simp only [pick, dif_pos hex]
  exact hι _ _ ((Classical.choose_spec hex).trans h.symm)

/-- Among all events, the event of a good name is its node. -/
theorem pick_node {e : Node runs} {n : Name Th L} (hn : Good runs n) : pick runs (fun e => e) e n = ⟨n, hn⟩ :=
  pick_eq (fun _ _ h => Subtype.ext h) rfl

/-- With no unit in the runs, no name is a unit's. -/
theorem not_unit (hu : ∀ t, ∀ r ∈ runs t, r.unit = []) {t : Th} {i u j : Nat} : ¬Good runs (.unit t i u j) := by
  intro h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  simp only [unitAt, Option.bind_eq_some_iff] at hb
  obtain ⟨r, hr, bs, hbs, -⟩ := hb
  rw [hu t r (List.mem_of_getElem? hr)] at hbs; cases hbs

namespace On

variable {E : Type} {ι : E → Node runs} {σ : E → Nat}

/-- An event is its name's, among any events. -/
theorem ev_own {e : E} {t : Th} {i k j : Nat} {h : Good runs (.own t i k j)} (he : ι e = ⟨.own t i k j, h⟩) {x : Ev L}
    (hx : ownAt runs t i k j = some x) : (On P runs ι σ).ev e = .own t (t, i) k x := by
  have : (ownAt runs t i k j).get h = x := Option.some.inj ((Option.some_get h).trans hx)
  show (ev P runs (pick runs ι e) (ι e) : Event (ids Th Cta Clu L) E) = _
  rw [he]; show (Event.own t (t, i) k ((ownAt runs t i k j).get h) : Event (ids Th Cta Clu L) E) = _; rw [this]

/-- A unit's event among any events: its issue and a copy's source the chosen events of their names. -/
theorem ev_unit {e : E} {t : Th} {i u j : Nat} {h : Good runs (.unit t i u j)} (he : ι e = ⟨.unit t i u j, h⟩)
    {b : Access L Nat .unit} (hb : unitAt runs t i u j = some b) :
    (On P runs ι σ).ev e = .unit (pick runs ι e (.own t i 0 u)) ⟨b.fp, b.op.mapR fun s => pick runs ι e (.unit t i u s)⟩ := by
  have : (unitAt runs t i u j).get h = b := Option.some.inj ((Option.some_get h).trans hb)
  show (ev P runs (pick runs ι e) (ι e) : Event (ids Th Cta Clu L) E) = _
  rw [he]; simp only [ev, this]

/-- An initial value among any events is a location's. -/
theorem isInit {e : E} (h : (On P runs ι σ).IsInit e) : ∃ l, ι e = ⟨.init l, trivial⟩ := by
  obtain ⟨l, v, he⟩ := h
  obtain ⟨⟨n, hn⟩, hι⟩ : ∃ n, ι e = n := ⟨_, rfl⟩
  change (ev P runs (pick runs ι e) (ι e) : Event (ids Th Cta Clu L) E) = _ at he
  rw [hι] at he
  cases n with
  | init l' => exact ⟨l', hι⟩
  | own => simp [ev] at he
  | unit => simp [ev] at he

/-- No event is a unit's, among any events, where the runs start none. -/
theorem no_unit (hu : ∀ t, ∀ r ∈ runs t, r.unit = []) : ∀ e i b, (On P runs ι σ).ev e ≠ .unit i b := by
  intro e i b he
  obtain ⟨⟨n, hn⟩, hι⟩ : ∃ n, ι e = n := ⟨_, rfl⟩
  change (ev P runs (pick runs ι e) (ι e) : Event (ids Th Cta Clu L) E) = _ at he
  rw [hι] at he
  cases n with
  | init l => cases he
  | own => cases he
  | unit => exact not_unit hu hn

end On

theorem ev_own {t : Th} {i k j : Nat} (h : Good runs (.own t i k j)) {x : Ev L} (hx : ownAt runs t i k j = some x) :
    (X P runs ρ).ev ⟨.own t i k j, h⟩ = .own t (t, i) k x := On.ev_own rfl hx

/-- **A unit's event** of the execution: its issue and a copy's source the events of their names (`pick_node`, where
they are good). -/
theorem ev_unit {t : Th} {i u j : Nat} (h : Good runs (.unit t i u j)) {b : Access L Nat .unit}
    (hb : unitAt runs t i u j = some b) :
    (X P runs ρ).ev ⟨.unit t i u j, h⟩ = .unit (pick runs (fun e => e) ⟨.unit t i u j, h⟩ (.own t i 0 u))
      ⟨b.fp, b.op.mapR fun s => pick runs (fun e => e) ⟨.unit t i u j, h⟩ (.unit t i u s)⟩ := On.ev_unit rfl hb

/-- An event of the execution is its name's. -/
theorem node {e : Node runs} {t : Th} {i k : Nat} {x : Ev L} (he : (X P runs ρ).ev e = .own t (t, i) k x) :
    ∃ j h, e = ⟨.own t i k j, h⟩ ∧ ownAt runs t i k j = some x := by
  obtain ⟨n, hg⟩ := e
  cases n with
  | init l => cases he
  | own t' i' k' j =>
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hg
    rw [ev_own hg hx'] at he
    obtain ⟨rfl, h1, rfl, rfl⟩ := Event.own.inj he
    cases h1
    exact ⟨j, hg, rfl, hx'⟩
  | unit t' i' u' j =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hg
    rw [ev_unit hg hb] at he; cases he

/-- **A unit's event of the execution is its name's**: at a unit's position, its issue the event at the issue's
position, its body the runs' there with a copy's source named by position. -/
theorem unit_node (hc : ∀ t, ∀ r ∈ runs t, r.Closed) {e i : Node runs} {b' : Access L (Node runs) .unit}
    (he : (X P runs ρ).ev e = .unit i b') : ∃ t ii u j h b, e = ⟨.unit t ii u j, h⟩ ∧ unitAt runs t ii u j = some b ∧
      i.1 = .own t ii 0 u ∧ Access.mk b'.fp (b'.op.mapR Subtype.val) = ⟨b.fp, b.op.mapR (.unit t ii u)⟩ := by
  obtain ⟨n, hg⟩ := e
  cases n with
  | init l => cases he
  | own t' i' k' j =>
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hg
    rw [ev_own hg hx'] at he; cases he
  | unit t ii u j =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hg
    rw [ev_unit hg hb] at he
    obtain ⟨c, hci⟩ := StepOut.Closed.issue hc hg
    have hgi : Good runs (.own t ii 0 u) := by simp [Good, hci]
    obtain ⟨rfl, rfl⟩ := Event.unit.inj he
    refine ⟨t, ii, u, j, hg, b, rfl, hb, by rw [pick_node hgi], ?_⟩
    obtain ⟨fp, x⟩ := b
    cases x with
    | copy s =>
      obtain ⟨fp', o, v, hs⟩ := StepOut.Closed.source hc hb
      have hgs : Good runs (.unit t ii u s) := by simp [Good, hs]
      simp only [Op.mapR, pick_node hgs]
    | read => rfl
    | write => rfl
    | rmw => rfl

/-- No event is a unit's, where the runs start none. -/
theorem no_unit (hu : ∀ t, ∀ r ∈ runs t, r.unit = []) : ∀ e i b, (X P runs ρ).ev e ≠ .unit i b :=
  On.no_unit hu

/-- With no unit in the runs, no order among units' events (`UnitOrder.none`). -/
theorem units_none (hu : ∀ t, ∀ r ∈ runs t, r.unit = []) : ∀ a b, UnitOrder (X P runs ρ) a b → ρ a < ρ b :=
  fun _ _ h => (UnitOrder.none (no_unit hu) h).elim

/-- An event of the thread of an event `⟨.own t …⟩` is `t`'s. -/
theorem same_thread {t : Th} {i k j : Nat} {h : Good runs (.own t i k j)} {z : Node runs}
    (hs : (X P runs ρ).SameThread ⟨.own t i k j, h⟩ z) : ∃ i' k' j' h', z = ⟨.own t i' k' j', h'⟩ := by
  obtain ⟨t1, r, k1, x1, r', k', y, h1, h2⟩ := hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [ev_own h hx] at h1
  obtain ⟨n, hz⟩ := z
  cases n with
  | unit t2 i2 u2 j2 =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hz
    rw [ev_unit hz hb] at h2; cases h2
  | init l => cases h2
  | own t2 i2 k2 j2 =>
    obtain ⟨xz, hxz⟩ := Option.isSome_iff_exists.1 hz
    rw [ev_own hz hxz] at h2
    obtain ⟨rfl, -, -, -⟩ := Event.own.inj h1
    obtain ⟨rfl, -, -, -⟩ := Event.own.inj h2
    exact ⟨_, _, _, hz, rfl⟩

/-- An observation's source writes every location its reader reads (`MorallyStrong`'s footprints). -/
theorem obs_in {w r : Node runs} (h : (X P runs ρ).Obs w r) {l : L} (hl : (X P runs ρ).In r l) :
    (X P runs ρ).Writes w ∧ (X P runs ρ).In w l := by
  have ms : ∀ w r, (X P runs ρ).MorallyStrong w r → (∃ l, (X P runs ρ).rf w l r) → ∀ l, (X P runs ρ).In r l →
      (X P runs ρ).Writes w ∧ (X P runs ρ).In w l := by
    rintro w r ⟨-, -, hfp⟩ ⟨l', hrf⟩ l hl
    exact ⟨hrf.2.2.2.1, (hfp (.inr hrf.2.2.2.1) (.inl hrf.1) l).2 hl⟩
  rcases h with h | ⟨h, hms⟩
  · induction h generalizing l with
    | single hh => exact ms _ _ hh.2 hh.1 l hl
    | tail _ hh ih => exact ih (ms _ _ hh.2 hh.1 l hl).2
  · obtain ⟨c, ⟨⟨l1, hrf1⟩, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    have hr : (X P runs ρ).Reads r := by
      cases h with
      | single hh => exact hh.1.elim fun _ hrf => hrf.1
      | tail _ hh => exact hh.1.elim fun _ hrf => hrf.1
    exact ⟨hrf1.2.2.2.1, (hms.2.2 (.inr hrf1.2.2.2.1) (.inl hr) l).2 hl⟩

/-- Each event is what the runs have at its name, where their records are closed. -/
theorem evAt (hc : ∀ t, ∀ r ∈ runs t, r.Closed) (e : Node runs) :
    P.evAt runs e.1 = some (((X P runs ρ).ev e).mapE Subtype.val) := by
  obtain ⟨n, h⟩ := e
  cases n with
  | init l => rfl
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    rw [ev_own h hx]; simp [Prog.evAt, hx, Event.mapE]
  | unit t i u j =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t', ii, u', j', h', b', he, hb', hi, hm⟩ := unit_node (ρ := ρ) hc (ev_unit (P := P) (ρ := ρ) h hb)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t' = t ∧ ii = i ∧ u' = u ∧ j' = j := by
      have := congrArg Subtype.val he; simp only at this; cases this; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hb] at hb'; cases hb'
    rw [ev_unit (P := P) (ρ := ρ) h hb]
    simp only [Event.mapE] at hi hm ⊢
    simp only [unitAt, Option.bind_eq_some_iff] at hb
    obtain ⟨r, hr, bs, hbs, hj⟩ := hb
    simp [Prog.evAt, hr, hbs, hj, hi, hm]

/-- **It executes the runs**, where their records are closed (`StepOut.Closed`; every record that starts no unit is,
`StepOut.Closed.of_nil`), at every rank. -/
theorem executes (hc : ∀ t, ∀ r ∈ runs t, r.Closed) (ρ : Node runs → Nat := rk runs) :
    P.Executes runs (X P runs ρ) := by
  refine ⟨Subtype.val, Subtype.val_injective, fun n hn => ?_, evAt hc, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases n with
  | init l => exact ⟨⟨.init l, trivial⟩, rfl⟩
  | own t i k j => exact ⟨⟨.own t i k j, (by simpa [Prog.evAt] using hn : (ownAt runs t i k j).isSome = true)⟩, rfl⟩
  | unit t i u j =>
    refine ⟨⟨.unit t i u j, ?_⟩, rfl⟩
    simp only [Prog.evAt, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨_, r, hr, b, ⟨bs, hbs, hj⟩, -⟩ := hn
    simp [Good, unitAt, hr, hbs, hj]

theorem fp_init {l l' : L} (hl : (X P runs ρ).In ⟨.init l, trivial⟩ l') : l' = l := by
  simpa [Exec.In, Exec.fp, X, On, G0, ev] using hl

/-! ## The position rank -/

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.sum_cons]; rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- A record's part of its thread's bound. -/
theorem rec_le {t : Th} {i : Nat} {r : StepOut L} (hr : (runs t)[i]? = some r) :
    r.own.length + r.unit.length + r.size < M runs := by
  have h1 := le_sum (List.mem_map_of_mem (f := fun r : StepOut L => 1 + r.own.length + r.unit.length + r.size)
    (List.mem_of_getElem? hr))
  have h2 := le_sum (List.mem_map_of_mem
    (f := fun t => ((runs t).map fun r => 1 + r.own.length + r.unit.length + r.size).sum)
    (Finset.mem_toList.2 (Finset.mem_univ t)))
  simp only [M]; omega

/-- A thread's records are fewer than the bound. -/
theorem len_lt (t : Th) : (runs t).length < M runs := by
  have h0 : ∀ rs : List (StepOut L), rs.length ≤ (rs.map fun r => 1 + r.own.length + r.unit.length + r.size).sum := by
    intro rs; induction rs with
    | nil => simp
    | cons r rs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h2 := le_sum (List.mem_map_of_mem
    (f := fun t => ((runs t).map fun r => 1 + r.own.length + r.unit.length + r.size).sum)
    (Finset.mem_toList.2 (Finset.mem_univ t)))
  have := h0 (runs t)
  simp only [M]; omega

/-- A position's stage and index are below the thread's bound. -/
theorem bound {t : Th} {i k j : Nat} {x : Ev L} (h : (i, k, j, x) ∈ positions (runs t)) :
    k < M runs ∧ j < M runs := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩ := h
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx
  have hk := (List.getElem?_eq_some_iff.1 hst).1
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have h1 : st.length ≤ (r.own.map List.length).sum := le_sum (List.mem_map_of_mem (List.mem_of_getElem? hst))
  have h2 := rec_le hr
  simp only [StepOut.size] at h2; omega

/-- A unit's position and its event's are below the thread's bound. -/
theorem ubound {t : Th} {i u j : Nat} {b : Access L Nat .unit} (h : unitAt runs t i u j = some b) :
    u < M runs ∧ j < M runs := by
  simp only [unitAt, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, bs, hbs, hb⟩ := h
  have hu := (List.getElem?_eq_some_iff.1 hbs).1
  have hj := (List.getElem?_eq_some_iff.1 hb).1
  have h1 : bs.length ≤ (r.unit.map List.length).sum := le_sum (List.mem_map_of_mem (List.mem_of_getElem? hbs))
  have h2 := rec_le hr
  simp only [StepOut.size] at h2; omega

/-- Mixed radix: a digit below `B` under the number above it. -/
theorem mix_lt {B x y x' y' : Nat} (hy : y < B) (h : x < x' ∨ (x = x' ∧ y < y')) : x * B + y < x' * B + y' := by
  rcases h with h | ⟨rfl, h⟩
  · have : (x + 1) * B ≤ x' * B := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · omega

/-- Mixed radix, both ways: two numbers whose lower digits are below `B` compare lexicographically (`mix_lt`). -/
theorem mix_iff {B x y x' y' : Nat} (hy : y < B) (hy' : y' < B) :
    x * B + y < x' * B + y' ↔ x < x' ∨ (x = x' ∧ y < y') := by
  refine ⟨fun h => ?_, mix_lt hy⟩
  rcases Nat.lt_trichotomy x x' with h1 | rfl | h1
  · exact .inl h1
  · exact .inr ⟨rfl, by omega⟩
  · have := mix_lt (B := B) (y' := y) hy' (.inl h1); omega

theorem enc_lt {M i k j i' k' j' : Nat} (hk : k < M) (hj : j < M) (h : i < i' ∨ (i = i' ∧ k < k')) :
    (i * M + k) * M + j < (i' * M + k') * M + j' :=
  mix_lt hj (.inl (mix_lt hk h))

theorem enc_inj {M i k j i' k' j' : Nat} (hk : k < M) (hj : j < M) (hk' : k' < M) (hj' : j' < M)
    (h : (i * M + k) * M + j = (i' * M + k') * M + j') : i = i' ∧ k = k' ∧ j = j' := by
  rcases Nat.lt_trichotomy i i' with hi | rfl | hi
  · exact absurd h (Nat.ne_of_lt (enc_lt hk hj (.inl hi)))
  · rcases Nat.lt_trichotomy k k' with hk2 | rfl | hk2
    · exact absurd h (Nat.ne_of_lt (enc_lt hk hj (.inr ⟨rfl, hk2⟩)))
    · exact ⟨rfl, rfl, by omega⟩
    · exact absurd h.symm (Nat.ne_of_lt (enc_lt hk' hj' (.inr ⟨rfl, hk2⟩)))
  · exact absurd h.symm (Nat.ne_of_lt (enc_lt hk' hj' (.inl hi)))

/-- A digit below `c` and the number above it are read off `e * c + s`. -/
theorem digit {c e e' s s' : Nat} (hs : s < c) (hs' : s' < c) (h : e * c + s = e' * c + s') : e = e' ∧ s = s' := by
  rcases Nat.lt_trichotomy e e' with he | rfl | he
  · exact absurd h (Nat.ne_of_lt (mix_lt hs (.inl he)))
  · omega
  · exact absurd h.symm (Nat.ne_of_lt (mix_lt hs' (.inl he)))

/-- A rank's three digits, compared lexicographically: a key `x`, a thread's place `s` below `c`, a position `p` below
`B`. -/
theorem rank_lt {c B x x' s s' p p' : Nat} (hs : s < c) (hp : p < B)
    (h : x < x' ∨ (x = x' ∧ (s < s' ∨ (s = s' ∧ p < p')))) :
    1 + ((x * c + s) * B + p) < 1 + ((x' * c + s') * B + p') := by
  have h1 : x * c + s < x' * c + s' ∨ (x * c + s = x' * c + s' ∧ p < p') := by
    rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
    · exact .inl (mix_lt hs (.inl h))
    · exact .inl (by omega)
    · exact .inr ⟨rfl, h⟩
  have := mix_lt hp h1
  omega

/-- A rank's three digits are read off it. -/
theorem rank_digits {c B x x' s s' p p' : Nat} (hs : s < c) (hs' : s' < c) (hp : p < B) (hp' : p' < B)
    (h : 1 + ((x * c + s) * B + p) = 1 + ((x' * c + s') * B + p')) : x = x' ∧ s = s' ∧ p = p' := by
  obtain ⟨h1, rfl⟩ := digit (e := x * c + s) (e' := x' * c + s') hp hp' (by omega)
  obtain ⟨rfl, rfl⟩ := digit hs hs' h1
  exact ⟨rfl, rfl, rfl⟩

section Rank

variable {κ : Th → Nat → Nat → Nat → Nat} {σ : Th → Fin (Fintype.card Th)}

/-- A unit's event's digit past its issue is below the radix. -/
theorem digit_lt {b : Access L Nat .unit} {j : Nat} (hj : j < M runs) : 1 + tier b * M runs + j < S runs := by
  simp only [S]
  have := tier_lt b
  have : tier b * M runs ≤ 3 * M runs := Nat.mul_le_mul_right _ (by omega)
  omega

/-- A position's number is below the bound. -/
theorem posN_lt {i k j r : Nat} (hi : i < M runs) (hk : k < M runs) (hj : j < M runs) (hr : r < S runs) :
    posN runs i k j r < N runs := by
  have h := mix_lt (y' := 0) hr (.inl (enc_lt (i' := M runs) (k' := 0) (j' := 0) hk hj (.inl hi)))
  simpa [posN, N] using h

/-- Two positions' numbers compare as the positions, lexicographically. -/
theorem posN_lt_iff {i k j r i' k' j' r' : Nat} (hk : k < M runs) (hj : j < M runs) (hr : r < S runs)
    (hk' : k' < M runs) (hj' : j' < M runs) (hr' : r' < S runs) :
    posN runs i k j r < posN runs i' k' j' r' ↔
      i < i' ∨ (i = i' ∧ (k < k' ∨ (k = k' ∧ (j < j' ∨ (j = j' ∧ r < r'))))) := by
  have e2 : i * M runs + k = i' * M runs + k' ↔ i = i' ∧ k = k' := ⟨digit hk hk', fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have e3 : (i * M runs + k) * M runs + j = (i' * M runs + k') * M runs + j' ↔ i = i' ∧ k = k' ∧ j = j' :=
    ⟨enc_inj hk hj hk' hj', fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
  unfold posN
  rw [mix_iff hr hr', e3, mix_iff hj hj', e2, mix_iff hk hk']
  tauto

/-- Two positions with one number are one position. -/
theorem posN_inj {i k j r i' k' j' r' : Nat} (hk : k < M runs) (hj : j < M runs) (hr : r < S runs)
    (hk' : k' < M runs) (hj' : j' < M runs) (hr' : r' < S runs) (h : posN runs i k j r = posN runs i' k' j' r') :
    i = i' ∧ k = k' ∧ j = j' ∧ r = r' := by
  unfold posN at h
  obtain ⟨h1, rfl⟩ := digit hr hr' h
  obtain ⟨rfl, rfl, rfl⟩ := enc_inj hk hj hk' hj' h1
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A thread's event's position is below the bound. -/
theorem own_lt {t : Th} {i k j : Nat} {x : Ev L} (h : (i, k, j, x) ∈ positions (runs t)) :
    posN runs i k j 0 < N runs := by
  obtain ⟨hk, hj⟩ := bound h
  exact posN_lt (lt_trans (positions_prefix (List.prefix_refl _) h).2 (len_lt t)) hk hj (by simp only [S]; omega)

/-- A unit's event's position is below the bound. -/
theorem unit_lt {t : Th} {i u j : Nat} {b : Access L Nat .unit} (h : unitAt runs t i u j = some b) :
    i < M runs ∧ u < M runs ∧ j < M runs ∧ posN runs i 0 u (1 + tier b * M runs + j) < N runs := by
  obtain ⟨hu, hj⟩ := ubound h
  have hi : i < M runs := by
    simp only [unitAt, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, -⟩ := h
    exact lt_trans (List.getElem?_eq_some_iff.1 hr).1 (len_lt t)
  exact ⟨hi, hu, hj, posN_lt hi (by omega) hu (digit_lt hj)⟩

theorem keyRank_own {t : Th} {i k j : Nat} :
    keyRank runs κ σ (.own t i k j) = 1 + ((κ t i k j * Fintype.card Th + σ t) * N runs + posN runs i k j 0) := rfl

theorem keyRank_unit {t : Th} {i u j : Nat} {b : Access L Nat .unit} (h : unitAt runs t i u j = some b) :
    keyRank runs κ σ (.unit t i u j) =
      1 + ((κ t i 0 u * Fintype.card Th + σ t) * N runs + posN runs i 0 u (1 + tier b * M runs + j)) := by
  simp only [keyRank, h, Option.elim]

/-- The rank puts the initial values first. -/
theorem keyRank_pos : ∀ e : Node runs, ¬(X P runs ρ).IsInit e → 0 < keyRank runs κ σ e.1 := by
  rintro ⟨n, h⟩ hi
  cases n with
  | init l => exact absurd ⟨l, _, rfl⟩ hi
  | own _ _ _ _ => simp only [keyRank]; omega
  | unit _ _ _ _ => simp only [keyRank]; omega

/-- The thread of an event other than an initial value. -/
def thd : Name Th L → Option Th
  | .init _ => none
  | .own t .. | .unit t .. => some t

/-- The thread of an event other than an initial value. -/
theorem thd_some {n : Name Th L} (h : ∀ l, n ≠ .init l) : ∃ t, thd n = some t := by
  cases n with
  | init l => exact absurd rfl (h l)
  | own t _ _ _ => exact ⟨t, rfl⟩
  | unit t _ _ _ => exact ⟨t, rfl⟩

/-- **The rank tells apart every two events but initial values**, where `σ` tells threads apart. -/
theorem keyRank_inj (hσ : Function.Injective σ) {a b : Name Th L} (ha : Good runs a) (hb : Good runs b) {t t' : Th}
    (hta : thd a = some t) (htb : thd b = some t') (h : keyRank runs κ σ a = keyRank runs κ σ b) : a = b := by
  have hS : 0 < S runs := by simp only [S]; omega
  cases a with
  | init l => cases hta
  | own t1 i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨hk, hj⟩ := bound (ownAt_mem hx)
    cases b with
    | init l => cases htb
    | own t2 i' k' j' =>
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨hk', hj'⟩ := bound (ownAt_mem hx')
      rw [keyRank_own, keyRank_own] at h
      obtain ⟨-, hs, hp⟩ := rank_digits (σ t1).isLt (σ t2).isLt (own_lt (ownAt_mem hx)) (own_lt (ownAt_mem hx')) h
      obtain rfl := hσ (Fin.ext hs)
      obtain ⟨rfl, rfl, rfl, -⟩ := posN_inj hk hj hS hk' hj' hS hp
      rfl
    | unit t2 i' u' j' =>
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨-, hu', hj', hp'⟩ := unit_lt hb'
      rw [keyRank_own, keyRank_unit hb'] at h
      obtain ⟨-, -, hp⟩ := rank_digits (σ t1).isLt (σ t2).isLt (own_lt (ownAt_mem hx)) hp' h
      obtain ⟨-, -, -, h0⟩ := posN_inj hk hj hS (by omega) hu' (digit_lt hj') hp
      omega
  | unit t1 i u j =>
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨-, hu, hj, hp0⟩ := unit_lt hb0
    cases b with
    | init l => cases htb
    | own t2 i' k' j' =>
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨hk', hj'⟩ := bound (ownAt_mem hx')
      rw [keyRank_unit hb0, keyRank_own] at h
      obtain ⟨-, -, hp⟩ := rank_digits (σ t1).isLt (σ t2).isLt hp0 (own_lt (ownAt_mem hx')) h
      obtain ⟨-, -, -, h0⟩ := posN_inj (by omega) hu (digit_lt hj) hk' hj' hS hp
      omega
    | unit t2 i' u' j' =>
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.1 hb
      obtain ⟨-, hu', hj', hp1⟩ := unit_lt hb1
      rw [keyRank_unit hb0, keyRank_unit hb1] at h
      obtain ⟨-, hs, hp⟩ := rank_digits (σ t1).isLt (σ t2).isLt hp0 hp1 h
      obtain rfl := hσ (Fin.ext hs)
      obtain ⟨rfl, -, rfl, h4⟩ := posN_inj (by omega) hu (digit_lt hj) (by omega) hu' (digit_lt hj') hp
      obtain ⟨-, rfl⟩ := digit hj hj' (by omega : tier b0 * M runs + j = tier b1 * M runs + j')
      rfl

/-- **The rank tells overlapping events apart**, where `σ` tells threads apart. -/
theorem keyRank_ne (hσ : Function.Injective σ) :
    ∀ a b, (X P runs ρ).Overlap a b → a ≠ b → keyRank runs κ σ a.1 ≠ keyRank runs κ σ b.1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨l, hla, hlb⟩ hne heq
  have hpos : ∀ n : Name Th L, (∀ l, n ≠ .init l) → 0 < keyRank runs κ σ n := by
    intro n h; cases n with
    | init l => exact absurd rfl (h l)
    | own _ _ _ _ => simp only [keyRank]; omega
    | unit _ _ _ _ => simp only [keyRank]; omega
  by_cases hai : ∃ la, a = .init la <;> by_cases hbi : ∃ lb, b = .init lb
  · obtain ⟨la, rfl⟩ := hai; obtain ⟨lb, rfl⟩ := hbi
    obtain rfl := fp_init hla; obtain rfl := fp_init hlb; exact hne rfl
  · obtain ⟨la, rfl⟩ := hai
    have := hpos b fun l h => hbi ⟨l, h⟩
    change 0 = keyRank runs κ σ b at heq; omega
  · obtain ⟨lb, rfl⟩ := hbi
    have := hpos a fun l h => hai ⟨l, h⟩
    change keyRank runs κ σ a = 0 at heq; omega
  · obtain ⟨t, ht⟩ := thd_some fun l h => hai ⟨l, h⟩
    obtain ⟨t', ht'⟩ := thd_some fun l h => hbi ⟨l, h⟩
    exact hne (Subtype.ext (keyRank_inj hσ ha hb ht ht' heq))

/-- **Two thread events compare by key, then thread, then position.** -/
theorem keyRank_lt {t t' : Th} {i k j i' k' j' : Nat} (h : Good runs (.own t i k j))
    (h' : Good runs (.own t' i' k' j')) :
    keyRank runs κ σ (.own t i k j) < keyRank runs κ σ (.own t' i' k' j') ↔ κ t i k j < κ t' i' k' j' ∨
      (κ t i k j = κ t' i' k' j' ∧ ((σ t : Nat) < σ t' ∨ ((σ t : Nat) = σ t' ∧
        posN runs i k j 0 < posN runs i' k' j' 0))) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 h'
  rw [keyRank_own, keyRank_own, Nat.add_lt_add_iff_left, mix_iff (own_lt (ownAt_mem hx)) (own_lt (ownAt_mem hx')),
    mix_iff (σ t).isLt (σ t').isLt,
    show κ t i k j * Fintype.card Th + σ t = κ t' i' k' j' * Fintype.card Th + σ t' ↔
      κ t i k j = κ t' i' k' j' ∧ (σ t : Nat) = σ t' from ⟨digit (σ t).isLt (σ t').isLt, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩]
  tauto

/-- Program order is between two of a thread's events, the earlier record or stage first. -/
theorem po_pos {a b : Node runs} (h : (X P runs ρ).po a b) : ∃ t i k j i' k' j', a.1 = .own t i k j ∧
    b.1 = .own t i' k' j' ∧ (i < i' ∨ (i = i' ∧ k < k')) := by
  obtain ⟨na, ha⟩ := a
  obtain ⟨nb, hb⟩ := b
  obtain ⟨t, r, r', k, k', x, y, hea, heb, hor⟩ := h
  have hown : ∀ {n : Name Th L} (hn : Good runs n) {t : Th} {r : Th × Nat} {k : Nat} {x : Ev L},
      (X P runs ρ).ev ⟨n, hn⟩ = .own t r k x → ∃ j, n = .own t r.2 k j ∧ r = (t, r.2) := by
    intro n hn t r k x he
    cases n with
    | init l => cases he
    | own t' i' k' j' =>
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hn
      rw [ev_own hn hx'] at he
      obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj he
      exact ⟨j', rfl, rfl⟩
    | unit t' i' u' j' =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hn
      rw [ev_unit hn hb] at he; cases he
  obtain ⟨ja, rfl, hra⟩ := hown ha hea
  obtain ⟨jb, rfl, hrb⟩ := hown hb heb
  refine ⟨t, r.2, k, ja, r'.2, k', jb, rfl, rfl, ?_⟩
  rw [hra, hrb] at hor
  simpa [X, On, G0] using hor

/-- **Program order goes up the rank** where the key never falls along a thread (`Mono`). -/
theorem keyRank_po (hmono : Mono runs κ) : ∀ a b, (X P runs ρ).po a b → keyRank runs κ σ a.1 < keyRank runs κ σ b.1 := by
  intro a b h
  obtain ⟨t, i, k, j, i', k', j', ha, hb, hor⟩ := po_pos h
  have hga : Good runs (.own t i k j) := ha ▸ a.2
  have hgb : Good runs (.own t i' k' j') := hb ▸ b.2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hga
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hgb
  obtain ⟨hk, hj⟩ := bound (ownAt_mem hx)
  rw [ha, hb, keyRank_own, keyRank_own]
  refine rank_lt (σ t).isLt (own_lt (ownAt_mem hx)) ?_
  rcases Nat.lt_or_eq_of_le (hmono _ _ _ _ _ _ _ _ _ hx hx' hor) with hlt | heq
  · exact .inl hlt
  · exact .inr ⟨heq, .inr ⟨rfl, mix_lt (by simp only [S]; omega) (.inl (enc_lt hk hj hor))⟩⟩

/-- **A unit's event and its rank**: its name, its issue's, its body (`tier` read through `mapR`), and its rank, its
issue's key, thread and position, past the issue by tier and position. -/
theorem unit_rank (hc : ∀ t, ∀ r ∈ runs t, r.Closed) {e i : Node runs} {b' : Access L (Node runs) .unit}
    (he : (X P runs ρ).ev e = .unit i b') : ∃ t ii u j b, e.1 = .unit t ii u j ∧ i.1 = .own t ii 0 u ∧
      Access.mk b'.fp (b'.op.mapR Subtype.val) = ⟨b.fp, b.op.mapR (.unit t ii u)⟩ ∧ unitAt runs t ii u j = some b ∧
      ii < M runs ∧ u < M runs ∧ j < M runs ∧ tier b' = tier b ∧
      keyRank runs κ σ e.1 = 1 + ((κ t ii 0 u * Fintype.card Th + σ t) * N runs +
        posN runs ii 0 u (1 + tier b * M runs + j)) ∧
      keyRank runs κ σ i.1 = 1 + ((κ t ii 0 u * Fintype.card Th + σ t) * N runs + posN runs ii 0 u 0) := by
  obtain ⟨t, ii, u, j, h, b, rfl, hb, hi, hm⟩ := unit_node hc he
  obtain ⟨hii, hu, hj, -⟩ := unit_lt hb
  refine ⟨t, ii, u, j, b, rfl, hi, hm, hb, hii, hu, hj, ?_, keyRank_unit hb, by rw [hi]; rfl⟩
  rw [← tier_mapR Subtype.val b', hm, tier_mapR]

/-- An access of a unit (`obj` false) is no signal: a read, a write, a copy or a reduction's element. -/
theorem access_tier {I : Ids} {E : Type} {G : Exec I E} {a i : E} {b : Access I.Loc E .unit} (he : G.ev a = .unit i b)
    (hob : G.obj a = false) : tier b ≤ 2 := by
  simp only [Exec.obj, Exec.acc?, he, Option.any_some] at hob
  obtain ⟨fp, x⟩ := b
  cases x with
  | read => simp [tier]
  | write => simp [tier]
  | copy => simp [tier]
  | rmw s u k v =>
    simp only [Op.obj] at hob; simp [tier, hob]

/-- A unit's event that reads is a read or a read-modify-write. -/
theorem reads_tier {I : Ids} {E : Type} {G : Exec I E} {a i : E} {b : Access I.Loc E .unit} (he : G.ev a = .unit i b)
    (h : G.Reads a) : tier b ≠ 2 := by
  simp only [Exec.Reads, Exec.acc?, he, Option.any_some] at h
  obtain ⟨fp, x⟩ := b
  cases x with
  | read => simp [tier]
  | write => simp [Op.reads] at h
  | copy => simp [Op.reads] at h
  | rmw s u k v => simp only [tier]; split_ifs <;> omega

/-- Renaming references by the identity preserves every event. -/
theorem mapE_id {I : Ids} {E : Type} (x : Event I E) : x.mapE id = x := by
  cases x with
  | unit i a => obtain ⟨_, op⟩ := a; cases op <;> rfl
  | _ => rfl

/-- The selected events keep their program order. -/
theorem po_map {E : Type} {ι : E → Node runs} {G : Exec (ids Th Cta Clu L) E}
    (event : ∀ e, Event.mapE ι (G.ev e) = (X P runs ρ).ev (ι e)) (ro : G.ro = (X P runs ρ).ro)
    (a b : E) (h : G.po a b) : (X P runs ρ).po (ι a) (ι b) := by
  obtain ⟨t, r, s, k, j, x, y, ha, hb, hor⟩ := h
  exact ⟨t, r, s, k, j, x, y, by rw [← event, ha]; rfl, by rw [← event, hb]; rfl, by rwa [← ro]⟩

/-- **The key rank orders the selected events of units.** The selection must
preserve each issuer and each copy source. Only a read of an MMA that writes
needs to be below the signal tier. Other units may write and then signal. -/
theorem keyRank_units_of_map {E : Type} {ι : E → Node runs} {G : Exec (ids Th Cta Clu L) E}
    (hmono : Mono runs κ) (hc : ∀ t, ∀ r ∈ runs t, r.Closed)
    (event : ∀ e, Event.mapE ι (G.ev e) = (X P runs ρ).ev (ι e)) (ro : G.ro = (X P runs ρ).ro)
    (hmma : ∀ {t n u j j' a z s o fp w v}, ownAt runs t n 0 u = some (.issue (.mma z s o)) →
      unitAt runs t n u j = some a → unitAt runs t n u j' = some ⟨fp, .write w v⟩ → tier a ≤ 2) :
    ∀ a b, UnitOrder G a b → keyRank runs κ σ (ι a).1 < keyRank runs κ σ (ι b).1 := by
  let key (e : Node runs) := keyRank runs κ σ e.1
  let rk' := key ∘ ι
  have mapU {u i : E} {a} (h : G.ev u = .unit i a) :
      (X P runs ρ).ev (ι u) = .unit (ι i) ⟨a.fp, a.op.mapR ι⟩ := by rw [← event, h]; rfl
  have offset {x i : Node runs} {a} (h : (X P runs ρ).ev x = .unit i a) :
      ∃ j < M runs, key x = key i + (1 + tier a * M runs + j) := by
    obtain ⟨_, _, _, j, _, _, _, _, _, _, _, hj, ht, hr, hi⟩ :=
      unit_rank (κ := κ) (σ := σ) hc h
    refine ⟨j, hj, ?_⟩
    unfold key
    rw [hr, hi, ht]
    unfold posN
    omega
  have unit (u i : E) (h : G.issueOf u = some i) : rk' i < rk' u := by
    obtain ⟨a, ha⟩ := Exec.unitOf_some h
    obtain ⟨j, _, he⟩ := offset (mapU ha)
    change key (ι i) < key (ι u)
    rw [he]
    omega
  have same {x y i : Node runs} {a b} (hx : (X P runs ρ).ev x = .unit i a) (hy : (X P runs ρ).ev y = .unit i b)
      (ht : tier a < tier b) : key x < key y := by
    obtain ⟨j, hj, hx'⟩ := offset hx
    obtain ⟨k, _, hy'⟩ := offset hy
    rw [hx', hy', Nat.add_lt_add_iff_left, Nat.add_assoc, Nat.add_assoc, Nat.add_lt_add_iff_left]
    exact mix_lt hj (.inl ht)
  -- Even at equal keys the entire unit precedes the next stage.
  have after (x i y : E) (hx : G.issueOf x = some i) (hpo : G.po i y) : rk' x < rk' y := by
    obtain ⟨a, hx⟩ := Exec.unitOf_some hx
    obtain ⟨t, n, u, j, b, _, hi, _, _, hn, hu, hj, _, hr, _⟩ :=
      unit_rank (κ := κ) (σ := σ) hc (mapU hx)
    obtain ⟨_, _, _, _, m, k, l, hi', hy, hor⟩ := po_pos (po_map event ro i y hpo)
    rw [hi] at hi'
    cases hi'
    have hgi : Good runs (.own t n 0 u) := hi ▸ (ι i).2
    have hgy : Good runs (.own t m k l) := hy ▸ (ι y).2
    obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp hgi
    obtain ⟨_, hf⟩ := Option.isSome_iff_exists.mp hgy
    simp only [rk', Function.comp_apply, key]
    rw [hr, hy, keyRank_own]
    refine rank_lt (σ t).isLt (posN_lt hn (by omega) hu (digit_lt hj)) ?_
    rcases Nat.lt_or_eq_of_le (hmono _ _ _ _ _ _ _ _ _ he hf hor) with h | h
    · exact .inl h
    · exact .inr ⟨h, .inr ⟨rfl, mix_lt (digit_lt hj) (.inl (enc_lt (by omega) hu hor))⟩⟩
  change ∀ a b, UnitOrder G a b → rk' a < rk' b
  rintro a b (h | (⟨i, fp, h⟩ | ⟨hr, i, z, s, o, fp, w, n, ⟨hu, hi⟩, hw⟩ | ⟨⟨i, ha, hb⟩, hw, m, ok, hm⟩ | ⟨_, h⟩) |
    ⟨i, j, _, _, ⟨hx, _⟩, ⟨hy, _⟩, hpo, _⟩ |
    ⟨ac, ⟨⟨i, ha, hb⟩, ho⟩ | ⟨i, c, ⟨ha, _⟩, hr⟩⟩)
  · exact unit b a h
  · -- A copy source has the same issuer and lies in the read tier.
    obtain ⟨t, n, u, j, _, ⟨_, op⟩, _, hb, hi, hm⟩ := unit_node hc (mapU h)
    cases op <;> simp only [Op.mapR, Access.mk.injEq, reduceCtorEq, and_false] at hm
    rename_i src
    obtain ⟨_, hm⟩ := hm
    have he := Op.copy.inj hm
    obtain ⟨_, _, _, hs⟩ := StepOut.Closed.source hc hb
    have hg : Good runs (.unit t n u src) := Option.isSome_iff_exists.mpr ⟨_, hs⟩
    have heq : ι a = ⟨.unit t n u src, hg⟩ := Subtype.ext he
    have hgi : Good runs (.own t n 0 u) := hi ▸ (ι i).2
    have hx := ev_unit (P := P) (ρ := ρ) hg hs
    rw [pick_node hgi, show (⟨_, hgi⟩ : Node runs) = ι i from Subtype.ext hi.symm, ← heq] at hx
    exact same hx (mapU h) (by simp [Op.mapR, tier])
  · change G.issueOf a = some i at hu
    change G.Reads a at hr
    obtain ⟨v, hv⟩ := Exec.unitOf_some hu
    obtain ⟨t, k, u, j, c, _, hui, _, ha, _, _, _, ht, _⟩ :=
      unit_rank (κ := κ) (σ := σ) hc (mapU hv)
    obtain ⟨_, _, _, j', _, ⟨fp', op⟩, _, hb, hui', he⟩ := unit_node hc (mapU hw)
    rw [hui] at hui'
    cases hui'
    obtain ⟨asyncOp,hiss⟩ := StepOut.Closed.issue hc (Option.isSome_iff_exists.mpr ⟨_,ha⟩)
    have hg : Good runs (.own t k 0 u) := hui ▸ (ι i).2
    have he' : (X P runs ρ).asyncOp (ι i) = G.asyncOp i := by
      rw [Exec.asyncOp, ← event, Exec.asyncOp]
      cases G.ev i with
      | own _ _ _ x => cases x <;> rfl
      | _ => rfl
    change G.asyncOp i = some (.mma z s o) at hi
    rw [← he', Exec.asyncOp, show ι i = ⟨_, hg⟩ from Subtype.ext hui, ev_own hg hiss] at hi
    have hi := Option.some.inj hi
    subst asyncOp
    cases op <;> simp only [Op.mapR, Access.mk.injEq, reduceCtorEq, and_false] at he
    rw [tier_mapR] at ht
    have ht : tier v ≤ 2 := by rw [ht]; exact hmma hiss ha hb
    apply same (mapU hv) (mapU hw)
    rw [tier_mapR, tier_mapR]
    exact lt_of_le_of_ne ht (reads_tier hv hr)
  · -- A map read is in the read tier, below every write of its unit.
    change G.issueOf a = some i at ha
    change G.issueOf b = some i at hb
    obtain ⟨⟨fp, x⟩, ha⟩ := Exec.unitOf_some ha
    obtain ⟨⟨fp', y⟩, hb⟩ := Exec.unitOf_some hb
    change G.operand? a = _ at hm
    change G.Writes b at hw
    simp only [Exec.operand?, Exec.acc?, ha, Option.bind_some] at hm
    simp only [Exec.Writes, Exec.acc?, hb, Option.any_some] at hw
    apply same (mapU ha) (mapU hb)
    rw [tier_mapR, tier_mapR]
    cases x <;> simp [Op.operand?] at hm
    cases y with
    | read => simp [Op.writes] at hw
    | rmw s u k v => simp only [tier]; split_ifs <;> omega
    | _ => simp [tier]
  · exact False.elim h
  · exact (after a i j hx hpo).trans (unit b j hy)
  · obtain ⟨as, ha⟩ := Exec.unitOf_some ha
    obtain ⟨bs, he⟩ := Exec.unitOf_some hb
    simp only [Exec.obj, Exec.acc?, he, Option.any_some] at ho
    have h₁ := access_tier ha ac
    have h₂ : tier bs = 3 := by
      obtain ⟨fp, o⟩ := bs
      cases o with
      | rmw st up k v => simp only [Op.obj] at ho; simp [tier, ho]
      | read st c v => cases c; simp [Op.obj] at ho
      | write | copy => simp [Op.obj] at ho
    apply same (mapU ha) (mapU he)
    rw [tier_mapR, tier_mapR]
    omega
  · unfold Exec.TrackedByArm at hr
    split at hr
    · exact after a i b ha (hr.2.po ro)
    · exact after a i b ha (hr.2.1.po ro)
    all_goals try exact after a i b ha hr.1
    · rename_i he
      exact (after a i _ ha hr.1).trans (unit b _ (by rw [Exec.issueOf, he]))
    · exact hr.elim

end Rank

namespace On

variable {E : Type} {ι : E → Node runs} {σ : E → Nat} (h0 : ∀ e, (On P runs ι σ).IsInit e → σ e = 0)
  (hpos : ∀ e, ¬(On P runs ι σ).IsInit e → 0 < σ e) (hinit : ∀ l, ∃ e, ι e = ⟨.init l, trivial⟩)
include h0 hpos hinit

omit h0 hpos in
/-- Every location's initial value is among the events. -/
theorem init_write (l : L) : ∃ e, (On P runs ι σ).IsInit e ∧ (On P runs ι σ).Writes e ∧ (On P runs ι σ).In e l := by
  obtain ⟨e₀, he₀⟩ := hinit l
  have hev : (On P runs ι σ).ev e₀ = .init l (P.init l) := by
    show (ev P runs (pick runs ι e₀) (ι e₀) : Event (ids Th Cta Clu L) E) = _; rw [he₀]; rfl
  exact ⟨e₀, Gen.of_init hev⟩

/-- Every read reads each of its bytes from some write: the byte's initial value, among the events, is ranked first
(`Gen.latest_total`). -/
theorem rf_total : ∀ r l, (On P runs ι σ).Reads r → ¬(On P runs ι σ).IsInit r → (On P runs ι σ).In r l →
    ∃ w, (On P runs ι σ).rf w l r := fun r l hr hi hl => by
  obtain ⟨e₀, hi₀, hw₀, hl₀⟩ := init_write (σ := σ) hinit l
  exact Gen.latest_total hr hi hl hw₀ hl₀ (by rw [h0 e₀ hi₀]; exact hpos r hi)

omit hpos in
/-- The chosen events are ranked with any SC relation that orders
exactly the SC fences by rank. In the absence of SC fences this includes
the empty relation of `On` itself. -/
theorem ranked (sc : E → E → Prop)
    (hs : ∀ a b, sc a b ↔ (On P runs ι σ).ScFence a ∧ (On P runs ι σ).ScFence b ∧ σ a < σ b)
    (hne : ∀ a b, (On P runs ι σ).Overlap a b → a ≠ b → σ a ≠ σ b)
    (hpo : ∀ a b, (On P runs ι σ).po a b → σ a < σ b) (hU : ∀ a b, UnitOrder { On P runs ι σ with sc } a b → σ a < σ b)
    (hsc : ∀ a b, (On P runs ι σ).ScFence a → (On P runs ι σ).ScFence b → a ≠ b → σ a ≠ σ b)
    (hx : (On P runs ι σ).WaitsSatisfied)
    (hrv : ∀ r, (On P runs ι σ).Reads r → ¬(On P runs ι σ).IsInit r →
      (On P runs ι σ).Returns (fun w l => (On P runs ι σ).rf w l r) ((On P runs ι σ).fp r) ((On P runs ι σ).rv r)) :
    Ranked { On P runs ι σ with sc } σ :=
  Gen.Seq.ranked (G := { On P runs ι σ with sc }) (rk := σ) ⟨hne, hsc,
    fun a b ha ho hn => lt_of_le_of_ne (by rw [h0 a ha]; exact Nat.zero_le _) (hne a b ho hn), hpo,
    fun u i h => hU i u (.inl h), UnitOrder.dep hU (fun _ _ _ h => h.2.2.2.2.2.1),
    fun a s h => hU a s (.inr (.inr (.inr h))), fun x y h => hU x y (.inr (.inr (.inl h))),
    fun _ _ _ => Iff.rfl, hrv, fun _ _ => Iff.rfl, hs, hx⟩
    fun _ l _ _ _ => init_write (σ := σ) hinit l

/-- **Admission without SC fences.** The distinct-rank condition on them is then empty. -/
theorem admitted (hne : ∀ a b, (On P runs ι σ).Overlap a b → a ≠ b → σ a ≠ σ b)
    (hpo : ∀ a b, (On P runs ι σ).po a b → σ a < σ b) (hU : ∀ a b, UnitOrder (On P runs ι σ) a b → σ a < σ b)
    (hsc : ∀ e, ¬(On P runs ι σ).ScFence e) (hx : (On P runs ι σ).WaitsSatisfied)
    (hrv : ∀ r, (On P runs ι σ).Reads r → ¬(On P runs ι σ).IsInit r →
      (On P runs ι σ).Returns (fun w l => (On P runs ι σ).rf w l r) ((On P runs ι σ).fp r) ((On P runs ι σ).rv r)) :
    (On P runs ι σ).Admitted :=
  (ranked h0 hinit (fun _ _ => False) (fun a _ => ⟨False.elim, fun h => (hsc a h.1).elim⟩)
    hne hpo hU (fun a _ ha => (hsc a ha).elim) hx hrv).admitted

end On

section Admit

variable (h0 : ∀ l, ρ ⟨.init l, trivial⟩ = 0) (hpos : ∀ e, ¬(X P runs ρ).IsInit e → 0 < ρ e)
include h0 hpos

theorem init_rank : ∀ e, (X P runs ρ).IsInit e → ρ e = 0 := fun e he => by
  obtain ⟨l, rfl⟩ := On.isInit he; exact h0 l

/-- Every read reads each of its bytes from some write: the byte's initial value is ranked first. -/
theorem rf_total : ∀ r l, (X P runs ρ).Reads r → ¬(X P runs ρ).IsInit r → (X P runs ρ).In r l →
    ∃ w, (X P runs ρ).rf w l r :=
  On.rf_total (init_rank h0 hpos) hpos fun _ => ⟨_, rfl⟩

/-- **The execution is admitted** where its rank puts the initial values first, tells overlapping events apart and
follows program order and the orders among units' events (`UnitOrder`; `units_none` where the runs start no unit), no
event is a `fence.sc`, every blocking read answers and every read returns what its sources wrote (`On.admitted`, all
events). -/
theorem admitted (hne : ∀ a b, (X P runs ρ).Overlap a b → a ≠ b → ρ a ≠ ρ b)
    (hpo : ∀ a b, (X P runs ρ).po a b → ρ a < ρ b) (hU : ∀ a b, UnitOrder (X P runs ρ) a b → ρ a < ρ b)
    (hsc : ∀ e, ¬(X P runs ρ).ScFence e) (hx : (X P runs ρ).WaitsSatisfied)
    (hrv : ∀ r, (X P runs ρ).Reads r → ¬(X P runs ρ).IsInit r →
      (X P runs ρ).Returns (fun w l => (X P runs ρ).rf w l r) ((X P runs ρ).fp r) ((X P runs ρ).rv r)) :
    (X P runs ρ).Admitted :=
  On.admitted (init_rank h0 hpos) hpos (fun _ => ⟨_, rfl⟩) hne hpo hU hsc hx hrv

end Admit

/-! ## The events done of a hang (`Exec.HangAt`) -/

/-- Among events done, the event of a name is the one among all events, where that one is done. -/
theorem pick_val {D : Node runs → Prop} (x : {e // D e}) (n : Name Th L) (h : D (pick runs (fun e => e) x.1 n)) :
    (pick runs Subtype.val x n).1 = pick runs (fun e => e) x.1 n := by
  by_cases hn : ∃ e' : Node runs, e'.1 = n
  · obtain ⟨e', he'⟩ := hn
    have h1 : pick runs (fun e => e) x.1 n = e' := pick_eq (fun _ _ h => Subtype.ext h) he'
    rw [h1] at h ⊢
    rw [pick_eq (ι := Subtype.val) (e' := ⟨e', h⟩) (fun _ _ h => Subtype.ext (Subtype.ext h)) he']
  · have h1 : ¬∃ e' : {e // D e}, (Subtype.val e').1 = n := fun ⟨e'', h''⟩ => hn ⟨e''.1, h''⟩
    simp only [pick, dif_neg hn, dif_neg h1]

/-- **The execution of the events `D`, done, performs them** (`Exec.HangAt`'s `RestrictsTo`), at any ranks, where each
done unit's event has its issue and a copy's source done. -/
theorem performs (D : Node runs → Prop) (σ : {e // D e} → Nat)
    (hD : ∀ e i b, D e → (X P runs ρ).ev e = .unit i b → D i ∧ ∀ fp s, b = ⟨fp, .copy s⟩ → D s) :
    (X P runs ρ).RestrictsTo D (On P runs Subtype.val σ) := by
  refine ⟨fun ⟨⟨n, h⟩, hDx⟩ => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases n with
  | init l => rfl
  | own t i k j => rfl
  | unit t i u j =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    have hX := ev_unit (P := P) (ρ := ρ) h hb
    obtain ⟨hDi, hDs⟩ := hD _ _ _ hDx hX
    rw [On.ev_unit (σ := σ) (ι := Subtype.val) (e := (⟨⟨.unit t i u j, h⟩, hDx⟩ : {e // D e})) rfl hb]
    change _ = (X P runs ρ).ev ⟨.unit t i u j, h⟩
    rw [hX]
    have hpi := pick_val (D := D) ⟨⟨.unit t i u j, h⟩, hDx⟩ (.own t i 0 u) hDi
    obtain ⟨fp, x⟩ := b
    cases x with
    | copy s =>
      have hps := pick_val (D := D) ⟨⟨.unit t i u j, h⟩, hDx⟩ (.unit t i u s) (hDs fp _ rfl)
      simp only [Event.mapE, Op.mapR, hpi, hps]
    | read => simp only [Event.mapE, Op.mapR, hpi]
    | write => simp only [Event.mapE, Op.mapR, hpi]
    | rmw => simp only [Event.mapE, Op.mapR, hpi]


/-- A read one of whose sources wrote an object's state may return that state (`Exec.Returns`). -/
theorem returns_obj {I : Ids} {E : Type} {G : Exec I E} {src : E → I.Loc → Prop} {fp : List I.Loc} {w₀ : E}
    {l₀ : I.Loc} (hs : src w₀ l₀) (ho : (G.wv w₀).obj = true) : G.Returns src fp (G.wv w₀) :=
  .inl ⟨ho, w₀, l₀, hs, rfl⟩

/-- Numbers below `256 ^ n` with the same `n` bytes are equal. -/
theorem eq_of_bytes : ∀ {n y m : Nat}, y < 256 ^ n → m < 256 ^ n →
    (∀ i < n, y / 256 ^ i % 256 = m / 256 ^ i % 256) → y = m
  | 0, y, m, hy, hm, _ => by simp at hy hm; omega
  | n + 1, y, m, hy, hm, h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have ih := eq_of_bytes (n := n) (y := y / 256) (m := m / 256)
      ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [← pow_succ]; exact hy))
      ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [← pow_succ]; exact hm))
      fun i hi => by have := h (i + 1) (by omega); rwa [pow_succ', ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul] at this
    have := Nat.div_add_mod y 256
    have := Nat.div_add_mod m 256
    omega

/-- **A wait fails on its word's last write among the events** (`Exec.Blocked`'s ordinary wait case):
where a waiting event `b` reads `l`, and the write of `l` among them that none ranks above wrote an object state `b`'s
condition does not answer, `b` fails on the coherence-last writes (coherence is the rank order). -/
theorem waits_fail {E : Type} {ι : E → Node runs} {σ : E → Nat} {b : Node runs} {l : L}
    (hbl : (X P runs ρ).In b l) {w₀ : E} (hw : (On P runs ι σ).Writes w₀) (hwl : (On P runs ι σ).In w₀ l)
    (hlast : ∀ w, (On P runs ι σ).Writes w → (On P runs ι σ).In w l → ¬σ w₀ < σ w)
    (ho : ((On P runs ι σ).wv w₀).obj = true)
    (hf : ((X P runs ρ).acc? b).map (fun a => (a.2.withVal ((On P runs ι σ).wv w₀)).answers) = some false) :
    (X P runs ρ).fp b ≠ [] ∧
      ∃ v, (On P runs ι σ).Returns (fun w l => (X P runs ρ).In b l ∧ (On P runs ι σ).Writes w ∧
          (On P runs ι σ).In w l ∧ ∀ w', (On P runs ι σ).Writes w' → (On P runs ι σ).In w' l →
            ¬(On P runs ι σ).co w w') ((X P runs ρ).fp b) v ∧
        ((X P runs ρ).acc? b).map (fun a => (a.2.withVal v).answers) = some false := by
  have hs : (X P runs ρ).In b l ∧ (On P runs ι σ).Writes w₀ ∧ (On P runs ι σ).In w₀ l ∧
      ∀ w', (On P runs ι σ).Writes w' → (On P runs ι σ).In w' l → ¬(On P runs ι σ).co w₀ w' :=
    ⟨hbl, hw, hwl, fun w' hw' hl' hco => hlast w' hw' hl' hco.2.2.2⟩
  exact ⟨List.ne_nil_of_mem hbl, _, returns_obj hs ho, hf⟩

/-- A byte whose only write ranked before the read is its initial value is read from it. -/
theorem rf_init {w r : Node runs} {l : L} (hrf : (X P runs ρ).rf w l r)
    (honly : ∀ w', (X P runs ρ).Writes w' → (X P runs ρ).In w' l → ρ w' < ρ r → (X P runs ρ).IsInit w') :
    w = ⟨.init l, trivial⟩ := by
  obtain ⟨l', v, hi⟩ := honly _ hrf.2.2.2.1 hrf.2.2.2.2.1 hrf.2.2.2.2.2.1
  obtain ⟨l'', he⟩ := On.isInit (P := P) (ι := fun e => e) (σ := ρ) ⟨l', v, hi⟩
  change w = _ at he; subst he
  obtain rfl := fp_init (P := P) (runs := runs) (ρ := ρ) hrf.2.2.2.2.1; rfl

/-- **A read's source**: at a rank telling overlapping events apart, a write of `l` ranked before the read and at
least every other write of `l` ranked before it is the read's source of `l`. -/
theorem rf_eq (hne : ∀ a b, (X P runs ρ).Overlap a b → a ≠ b → ρ a ≠ ρ b) {w r w₀ : Node runs} {l : L}
    (hrf : (X P runs ρ).rf w l r) (hw₀ : (X P runs ρ).Writes w₀) (hl₀ : (X P runs ρ).In w₀ l) (hlt : ρ w₀ < ρ r)
    (hmax : ∀ w', (X P runs ρ).Writes w' → (X P runs ρ).In w' l → ρ w' < ρ r → ρ w' ≤ ρ w₀) : w = w₀ := by
  obtain ⟨-, -, -, hw, hwl, hwr, hm⟩ := hrf
  have h1 := hm w₀ hw₀ hl₀ hlt
  have h2 := hmax w hw hwl hwr
  by_contra h
  exact hne w w₀ ⟨l, hwl, hl₀⟩ h (by omega)

/-- **A counted word's source**: where every non-initial write of `l` is, for some `t` meeting `S`, one ranked `f t`
writing `v t`, and each such `t` has a write of `l` ranked `f t`, above the initial values' rank 0, a read of `l` reads
its initial value (`v₀`), ranked before every such write, or the last such write ranked before it. -/
theorem rf_last {w r : Node runs} {l : L} (hrf : (X P runs ρ).rf w l r) (h0 : ρ ⟨.init l, trivial⟩ = 0)
    {v₀ : Val} (hv₀ : (X P runs ρ).wv ⟨.init l, trivial⟩ = v₀) {S : Th → Prop} {f : Th → Nat} {v : Th → Val}
    (hw : ∀ w', (X P runs ρ).Writes w' → (X P runs ρ).In w' l → ¬(X P runs ρ).IsInit w' →
      ∃ t, S t ∧ ρ w' = f t ∧ (X P runs ρ).wv w' = v t)
    (harr : ∀ t, S t → 0 < f t ∧ ∃ w', (X P runs ρ).Writes w' ∧ (X P runs ρ).In w' l ∧ ρ w' = f t) :
    ((∀ t, S t → ¬f t < ρ r) ∧ (X P runs ρ).wv w = v₀) ∨
      ∃ t, S t ∧ f t < ρ r ∧ (∀ t', S t' → f t' < ρ r → f t' ≤ f t) ∧ (X P runs ρ).wv w = v t := by
  obtain ⟨-, -, -, hwr, hwl, hlt, hmax⟩ := hrf
  by_cases hi : (X P runs ρ).IsInit w
  · obtain ⟨l'', he⟩ := On.isInit (P := P) (ι := fun e => e) (σ := ρ) hi
    change w = _ at he; subst he
    obtain rfl := fp_init (P := P) (runs := runs) (ρ := ρ) hwl
    refine .inl ⟨fun t ht hft => ?_, hv₀⟩
    obtain ⟨hpos, w', hw', hl', hρ'⟩ := harr t ht
    have := hmax w' hw' hl' (by omega)
    omega
  · obtain ⟨t, ht, hρ, hv⟩ := hw w hwr hwl hi
    refine .inr ⟨t, ht, hρ ▸ hlt, fun t' ht' hft' => ?_, hv⟩
    obtain ⟨-, w', hw', hl', hρ'⟩ := harr t' ht'
    have := hmax w' hw' hl' (by omega)
    omega

/-- **A read every source of which wrote its footprint, in order, the number `n`** returns `n`. -/
theorem returns_all {I : Ids} {E : Type} {G : Exec I E} {src : E → I.Loc → Prop} {fp : List I.Loc} {n : Nat}
    (hsrc : ∀ w l, src w l → G.fp w = fp ∧ G.wv w = .num n) (hnd : fp.Nodup)
    (hb : n < 2 ^ (fp.map fun l => (G.space l).bits).sum) :
    G.Returns src fp (.num n) := by
  refine .inr ⟨⟨n, rfl, hb⟩, fun w l hs => ⟨?_, fun i j x hl hj hx => ?_⟩⟩
  · rw [(hsrc w l hs).2]; rfl
  · obtain ⟨hfp, hw⟩ := hsrc w l hs
    rw [hfp] at hj
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨hj', hj⟩ := List.getElem?_eq_some_iff.1 hj
    obtain rfl := (List.Nodup.getElem_inj_iff hnd).1 hj
    rw [hw] at hx; exact hx

/-- **A read returns the write ranked last before it**, weighing only the writes ranked before it (so a
read-modify-write, which writes its own bytes, is one): where `w₀`, a write of the read's footprint of
the number `n`, ranks before the read, and every other non-initial write of one of its bytes ranked before the read
ranks before `w₀`. -/
theorem returns_prior (h0 : ∀ l, ρ ⟨.init l, trivial⟩ = 0) (hpos : ∀ e, ¬(X P runs ρ).IsInit e → 0 < ρ e)
    {r w₀ : Node runs} {n : Nat} (hw₀ : (X P runs ρ).Writes w₀) (hi₀ : ¬(X P runs ρ).IsInit w₀)
    (hfp : (X P runs ρ).fp w₀ = (X P runs ρ).fp r) (hnd : ((X P runs ρ).fp r).Nodup)
    (hv : (X P runs ρ).wv w₀ = .num n)
    (hb : n < 2 ^ (((X P runs ρ).fp r).map fun l => ((X P runs ρ).space l).bits).sum) (hlt : ρ w₀ < ρ r)
    (hout : ∀ w l, (X P runs ρ).Writes w → ¬(X P runs ρ).IsInit w → (X P runs ρ).In w l → l ∈ (X P runs ρ).fp r →
      w ≠ w₀ → ρ w < ρ r → ρ w < ρ w₀) :
    (X P runs ρ).Returns (fun w l => (X P runs ρ).rf w l r) ((X P runs ρ).fp r) (.num n) := by
  refine returns_all (fun w l hrf => ?_) hnd hb
  suffices he : w = w₀ by rw [he]; exact ⟨hfp,hv⟩
  obtain ⟨-, -, hlr, hw, hwl, hwlt, hmax⟩ := hrf
  have hl₀ : (X P runs ρ).In w₀ l := by show l ∈ (X P runs ρ).fp w₀; rw [hfp]; exact hlr
  have h1 := hmax w₀ hw₀ hl₀ hlt
  by_contra hne'
  by_cases hi : (X P runs ρ).IsInit w
  · obtain ⟨l', rfl⟩ := On.isInit hi
    have := hpos w₀ hi₀; rw [h0] at h1; omega
  · have := hout w l hw hi hwl hlr hne' hwlt; omega

/-- **A load returns the write ranked last before it**: where `w₀`, a write of the load's footprint of the number `n`,
ranks before the load and every other write of one of its bytes that is not an initial value ranks before `w₀` or
after the load. -/
theorem returns_last (h0 : ∀ l, ρ ⟨.init l, trivial⟩ = 0) (hpos : ∀ e, ¬(X P runs ρ).IsInit e → 0 < ρ e)
    {r w₀ : Node runs} {n : Nat} (hw₀ : (X P runs ρ).Writes w₀) (hi₀ : ¬(X P runs ρ).IsInit w₀)
    (hfp : (X P runs ρ).fp w₀ = (X P runs ρ).fp r) (hnd : ((X P runs ρ).fp r).Nodup)
    (hv : (X P runs ρ).wv w₀ = .num n)
    (hb : n < 2 ^ (((X P runs ρ).fp r).map fun l => ((X P runs ρ).space l).bits).sum) (hlt : ρ w₀ < ρ r)
    (hout : ∀ w l, (X P runs ρ).Writes w → ¬(X P runs ρ).IsInit w → (X P runs ρ).In w l → l ∈ (X P runs ρ).fp r →
      w ≠ w₀ → ρ w < ρ w₀ ∨ ρ r < ρ w) :
    (X P runs ρ).Returns (fun w l => (X P runs ρ).rf w l r) ((X P runs ρ).fp r) (.num n) :=
  returns_prior h0 hpos hw₀ hi₀ hfp hnd hv hb hlt fun w l hw hi hl hlr hne' hlt' =>
    (hout w l hw hi hl hlr hne').resolve_right (by omega)

/-! ## A read's source by its key -/

/-- An event that is no initial value has no initial value's name. -/
theorem not_init {e : Node runs} (hi : ¬(X P runs ρ).IsInit e) : ∀ l, e.1 ≠ .init l := by
  obtain ⟨n, hn⟩ := e
  rintro l (rfl : n = _)
  exact hi ⟨l, _, rfl⟩

/-- An initial value's write writes the program's initial value of its location. -/
theorem init_wv (l : L) : (X P runs ρ).wv ⟨.init l, trivial⟩ = P.init l := by
  simp [Exec.wv, X, On, G0, ev, Exec.acc?]

section Key

variable {κ : Th → Nat → Nat → Nat → Nat} {σ : Th → Fin (Fintype.card Th)}

/-- **A name's key** (`keyRank`'s first digit): a thread's event's own, a unit's event's its issue's, the initial
values' 0. -/
def keyOf (κ : Th → Nat → Nat → Nat → Nat) : Name Th L → Nat
  | .init _ => 0
  | .own t i k j => κ t i k j
  | .unit t i u _ => κ t i 0 u

/-- An event's rank by a key has its key as its first digit. -/
theorem keyRank_form {n : Name Th L} (hn : Good runs n) (hi : ∀ l, n ≠ .init l) :
    ∃ s p, s < Fintype.card Th ∧ p < N runs ∧
      keyRank runs κ σ n = 1 + ((keyOf κ n * Fintype.card Th + s) * N runs + p) := by
  cases n with
  | init l => exact absurd rfl (hi l)
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    exact ⟨σ t, _, (σ t).isLt, own_lt (ownAt_mem hx), rfl⟩
  | unit t i u j =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hn
    exact ⟨σ t, _, (σ t).isLt, (unit_lt hb).2.2.2, keyRank_unit hb⟩

/-- **A smaller key ranks first**, above the initial values. -/
theorem keyRank_key {a b : Name Th L} (ha : Good runs a) (hb : Good runs b) (hbi : ∀ l, b ≠ .init l)
    (h : keyOf κ a < keyOf κ b) : keyRank runs κ σ a < keyRank runs κ σ b := by
  obtain ⟨s', p', -, -, eb⟩ := keyRank_form (κ := κ) (σ := σ) hb hbi
  rw [eb]
  by_cases hai : ∃ l, a = .init l
  · obtain ⟨l, rfl⟩ := hai; simp only [keyRank]; omega
  · obtain ⟨s, p, hs, hp, ea⟩ := keyRank_form (κ := κ) (σ := σ) ha fun l h => hai ⟨l, h⟩
    rw [ea]; exact rank_lt hs hp (.inl h)

end Key

end Lachesis.Real
