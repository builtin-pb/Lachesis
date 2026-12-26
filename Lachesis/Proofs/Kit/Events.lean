import Proofs.Kit.Facts
import Mathlib.Data.Set.Finite.Lattice

/-!
# Kernel proofs: an execution's events read off the runs' records

An execution of runs (`Prog.Executes`) has, besides the locations' initial values, exactly the events the runs' records
hold, named by position. `positions` lists a thread's events with their positions (record, stage, index); for records
written out (a kernel's runs), `simp [positions]` computes the list, so a case split over a thread's events is a
membership in a short list, not a split over every position (`Prog.event_cases`). What every execution of runs has,
whatever the program: an event at each position (`Prog.Executes.own_event`), program order between a thread's accesses
(`access_order`), a thread event's CTA (`own_cta`), the program's initial values (`initial_value`), and, the names
being positions, finitely many thread events with any property (`finite_own`: a word's arrivals as a `Finset`). For runs
whose records start units (a bulk copy's, an MMA's): an event read off its name, a unit's (`Prog.unit_name`,
`Prog.unit_ev`) or a thread's (`Prog.own_name`), and a unit event's issuer, at stage 0 of a record that starts a unit
(`unit_issuer`).

**As far as its events go.** A hang (`Exec.HangAt`) stops in an execution of the events done, closed under the waits
for. That execution executes the runs up to its events (`Prog.ExecutesUpTo`, `Prog.Executes.performs`): it has no
event at every position, only at each blocking acquire's before an event it has, so the lemmas above hold there
(`Prog.ExecutesUpTo.own_event` and the rest), and a kernel's lemmas stated over it apply in the hang.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {L : Type}

/-- The events of records numbered from `n`, with their positions: record `i`, stage `k`, index `j`. -/
def posFrom (n : Nat) (rs : List (StepOut L)) : List (Nat × Nat × Nat × Ev L) :=
  (rs.zipIdx n).flatMap fun (r, i) => r.own.zipIdx.flatMap fun (st, k) => st.zipIdx.map fun (x, j) => (i, k, j, x)

/-- A thread's events with their positions. -/
def positions (rs : List (StepOut L)) : List (Nat × Nat × Nat × Ev L) := posFrom 0 rs

/-- Appended records' events: the second list's numbered after the first's. -/
theorem posFrom_append (n : Nat) (a b : List (StepOut L)) : posFrom n (a ++ b) = posFrom n a ++ posFrom (n + a.length) b := by
  simp [posFrom, List.zipIdx_append]

/-- Records holding no event of their own add none. -/
theorem posFrom_nil (n : Nat) {rs : List (StepOut L)} (h : ∀ r ∈ rs, r.own = []) : posFrom n rs = [] := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    have h1 := h r (by simp)
    have h2 := ih (n + 1) fun r' hr' => h r' (by simp [hr'])
    simp only [posFrom, List.zipIdx_cons, List.flatMap_cons, h1] at h2 ⊢
    simpa using h2

/-- **A loop's events**: the events of records `xs.flatMap f` numbered from `n`, each item giving `k` records, are item
`m`'s numbered from `n + k·m`. -/
theorem mem_posFrom_flatMap {α : Type} {f : α → List (StepOut L)} {k : Nat} (hk : ∀ a, (f a).length = k) (xs : List α)
    (n : Nat) (x : Nat × Nat × Nat × Ev L) :
    x ∈ posFrom n (xs.flatMap f) ↔ ∃ m a, xs[m]? = some a ∧ x ∈ posFrom (n + k * m) (f a) := by
  induction xs generalizing n with
  | nil => simp [posFrom]
  | cons a xs ih =>
    have hm : ∀ m, n + k * (m + 1) = n + k + k * m := fun m => by rw [Nat.mul_succ]; omega
    rw [List.flatMap_cons, posFrom_append, List.mem_append, hk, ih]
    constructor
    · rintro (h | ⟨m, b, hb, h⟩)
      · exact ⟨0, a, by simp, by simpa using h⟩
      · exact ⟨m + 1, b, by simpa using hb, by rwa [hm]⟩
    · rintro ⟨_ | m, b, hb, h⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb; exact .inl (by simpa using h)
      · exact .inr ⟨m, b, by simpa using hb, by rwa [hm] at h⟩

theorem mem_zipIdx_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : (x, i) ∈ l.zipIdx := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zipIdx, hi]⟩

/-- A prefix's events are the whole's, in its records. -/
theorem positions_prefix {rs rs' : List (StepOut L)} (h : rs <+: rs') {i k j : Nat} {x : Ev L}
    (hp : (i, k, j, x) ∈ positions rs) : (i, k, j, x) ∈ positions rs' ∧ i < rs.length := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp ⊢
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr
  obtain ⟨t, rfl⟩ := h
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨⟨r, i', ?_, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩, hi⟩
  simp only [List.mem_zipIdx_iff_getElem?]; rw [List.getElem?_append_left hi]; exact hr

variable {Th : Type} [DecidableEq Th]

/-- An event of the runs is at a position `positions` lists. -/
theorem ownAt_mem {runs : Th → List (StepOut L)} {t : Th} {i k j : Nat} {x : Ev L} (h : ownAt runs t i k j = some x) :
    (i, k, j, x) ∈ positions (runs t) := by
  simp only [ownAt, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, st, hst, hx⟩ := h
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists]
  exact ⟨r, i, mem_zipIdx_of_getElem? hr, st, k, mem_zipIdx_of_getElem? hst, x, j, mem_zipIdx_of_getElem? hx, rfl⟩

/-- An event at a position `positions` lists is the runs' there. -/
theorem ownAt_of_mem {runs : Th → List (StepOut L)} {t : Th} {i k j : Nat} {x : Ev L}
    (h : (i, k, j, x) ∈ positions (runs t)) : ownAt runs t i k j = some x := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩ := h
  simp only [List.mem_zipIdx_iff_getElem?, zero_add] at hr hst hx
  simp [ownAt, hr, hst, hx]

/-- **Prefixes' events**: where each thread's runs are a prefix of its records (issued records extending them past a
failed line, `Prog.Later`), the records hold the runs' events at the same positions, and the runs hold the records'
events at positions within them. -/
theorem ownAt_prefix {pre rs : Th → List (StepOut L)} (hpre : ∀ t, pre t <+: rs t) {t : Th} {i k j : Nat} {x : Ev L} :
    (ownAt pre t i k j = some x → ownAt rs t i k j = some x) ∧
      (i < (pre t).length → ownAt rs t i k j = some x → ownAt pre t i k j = some x) := by
  obtain ⟨tl, htl⟩ := hpre t
  refine ⟨fun h => ?_, fun hi h => ?_⟩
  · have hi : i < (pre t).length := by
      simp only [ownAt, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, -⟩ := h
      exact (List.getElem?_eq_some_iff.1 hr).1
    simpa only [ownAt, ← htl, List.getElem?_append_left hi] using h
  · simpa only [ownAt, ← htl, List.getElem?_append_left hi] using h

variable {Cta Clu R : Type} [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta] [Inhabited Clu]
  [Inhabited L] {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L host) E}
  {name : E → Name Th L}

/-- **What an event is**: in an execution of runs whose records start no unit, an initial value, or an event the runs
have at a position `positions` lists, named by that position. -/
theorem Prog.event_cases (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))
    (hu : ∀ (t : Th) (i : Nat) (r : StepOut L), (runs t)[i]? = some r → r.unit = []) (e : E) :
    (∃ l, name e = .init l ∧ G.ev e = .init l (P.init l)) ∨
      ∃ t i k j x, (i, k, j, x) ∈ positions (runs t) ∧ name e = .own t i k j ∧ G.ev e = .own t (t, i) k x := by
  rcases Prog.name_cases hn hu e with h | ⟨t, i, k, j, x, hnm, hx, he⟩
  · exact .inl h
  · exact .inr ⟨t, i, k, j, x, ownAt_mem hx, hnm, he⟩

/-- **A unit's event, by its name**: event `j` of unit `u` of a thread's record `n`, its issuer named by the record's
event `u` of stage 0, its work the unit's `j`th, its reference renamed. -/
theorem Prog.unit_name (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) {e i : E} {b : Access L E .unit}
    (he : G.ev e = .unit i b) : ∃ t n u j r b0, name e = .unit t n u j ∧ (runs t)[n]? = some r ∧
      (r.unit[u]?).bind (·[j]?) = some b0 ∧ name i = .own t n 0 u ∧ (⟨b.fp, b.op.mapR name⟩ : Access L _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩ := by
  have h := hn e
  rw [he] at h
  cases hne : name e with
  | init l => rw [hne] at h; simp [Prog.evAt, Event.mapE] at h
  | own t n k j => rw [hne] at h; simp [Prog.evAt, Event.mapE, Option.map_eq_some_iff] at h
  | unit t n u j =>
    rw [hne] at h
    simp only [Prog.evAt, Event.mapE] at h
    cases hr : (runs t)[n]? with
    | none => simp [hr] at h
    | some r =>
      cases ha : r.unit[u]? with
      | none => simp [hr, ha] at h
      | some a =>
        cases hb0 : a[j]? with
        | none => simp [hr, ha, hb0] at h
        | some b0 =>
          simp only [hr, ha, hb0, Option.bind_some, Option.map_some, Option.some.injEq, Event.unit.injEq] at h
          exact ⟨t, n, u, j, r, b0, rfl, hr, by simp [ha, hb0], h.1.symm, h.2.symm⟩

/-- The event a unit's name names: a unit event, its issuer named by its record's event `u` of stage 0, its work the
unit's, its reference renamed. -/
theorem Prog.unit_ev (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) {e : E} {t : Th} {n u j : Nat}
    {r : StepOut L} {b0 : Access L Nat .unit} (he : name e = .unit t n u j) (hr : (runs t)[n]? = some r)
    (hb : (r.unit[u]?).bind (·[j]?) = some b0) :
    ∃ i b, G.ev e = .unit i b ∧ name i = .own t n 0 u ∧ (⟨b.fp, b.op.mapR name⟩ : Access L _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩ := by
  have h := hn e
  rw [he] at h
  simp only [Prog.evAt, hr, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h
  cases hg : G.ev e with
  | init l v => rw [hg] at h; simp [Event.mapE] at h
  | own t' r' k x => rw [hg] at h; simp [Event.mapE] at h
  | unit i b =>
    rw [hg] at h
    simp only [Event.mapE, Event.unit.injEq] at h
    exact ⟨i, b, rfl, h.1.symm, h.2.symm⟩

/-- A thread's event, by its name: the event the runs have at its position, its record the thread's `n`th. -/
theorem Prog.own_name (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) {e : E} {t : Th} {r : Th × Nat}
    {k : Nat} {x : Ev L} (he : G.ev e = .own t r k x) :
    ∃ n j, r = (t, n) ∧ name e = .own t n k j ∧ ownAt runs t n k j = some x := by
  have h := hn e
  rw [he] at h
  cases hne : name e with
  | init l => rw [hne] at h; simp [Prog.evAt, Event.mapE] at h
  | own t' n' k' j =>
    rw [hne] at h
    simp only [Prog.evAt, Event.mapE, Option.map_eq_some_iff, Event.own.injEq] at h
    obtain ⟨x', hx', rfl, rfl, rfl, rfl⟩ := h
    exact ⟨n', j, rfl, rfl, hx'⟩
  | unit t' n' u j =>
    rw [hne] at h
    simp [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

/-- **A unit's issuer** is a thread's event at stage 0 of a record that starts a unit. -/
theorem Prog.Executes.unit_issuer (hx : P.Executes runs G) {e i : E} {b : Access L E .unit} (he : G.ev e = .unit i b) :
    ∃ t n r x, (runs t)[n]? = some r ∧ r.unit ≠ [] ∧ G.ev i = .own t (t, n) 0 x := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨t, n, u, j, r, b0, -, hr, hb, hi, -⟩ := Prog.unit_name hn he
  have hu : r.unit ≠ [] := by rintro h; simp [h] at hb
  have hox : (ownAt runs t n 0 u).isSome := by
    have h := hn i
    rw [hi] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, -⟩ := h
    simp [hx]
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 hox
  exact ⟨t, n, r, x, hr, hu, Prog.ev_own hn hi hx'⟩

/-- **The event at a position** of a thread's records, in an execution of the runs. -/
theorem Prog.Executes.own_event (hx : P.Executes runs G) {t : Th} {i k j : Nat} {x : Ev L}
    (hm : ownAt runs t i k j = some x) : ∃ e, G.ev e = .own t (t, i) k x := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  obtain ⟨e, he⟩ := hcov (.own t i k j) (by simp [Prog.evAt, hm])
  exact ⟨e, Prog.ev_own hn he hm⟩

/-- **The event of a record's unit access**, in an execution of the runs: the `j`th access `b0` of unit `u` of a
thread's record `n` is a unit event of `b0`'s footprint and operation (its reference renamed), issued by the record's
event `u` of stage 0. -/
theorem Prog.Executes.unit_event (hx : P.Executes runs G) {t : Th} {n u j : Nat} {r : StepOut L}
    {b0 : Access L Nat .unit} (hr : (runs t)[n]? = some r) (hb : (r.unit[u]?).bind (·[j]?) = some b0) {x : Ev L}
    (hix : ownAt runs t n 0 u = some x) :
    ∃ (e i : E) (b : Access L E .unit), G.ev e = .unit i b ∧ G.ev i = .own t (t, n) 0 x ∧
      ∃ name' : E → Name Th L, (⟨b.fp, b.op.mapR name'⟩ : Access L _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩ := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  obtain ⟨e, he⟩ := hcov (.unit t n u j) (by
    simp only [Prog.evAt, hr, Option.bind_some]
    cases hu : r.unit[u]? with
    | none => simp [hu] at hb
    | some us => simp only [hu, Option.bind_some] at hb ⊢; simp [hb])
  obtain ⟨i, b, hev, hi, hbb⟩ := Prog.unit_ev hn he hr hb
  exact ⟨e, i, b, hev, Prog.ev_own hn hi hix, name, hbb⟩

/-- **Program order** between two of a thread's ordinary accesses, as `CausalPo`: an earlier record, or an earlier stage
of one. An allocator's step at either end, `Exec.BaseCause.of_po_acc`. -/
theorem Prog.Executes.access_order (hx : P.Executes runs G) {a b : E} {t : Th} {i i' k k' : Nat} {fp fp' : List L}
    {x y : Op Empty .thread} (ha : G.ev a = .own t (t, i) k (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t (t, i') k' (.acc ⟨fp', y⟩))
    (h : i < i' ∨ (i = i' ∧ k < k'))
    (hk : G.tcgen05 a = G.tcgen05 b := by simp [Exec.tcgen05, *])
    (hn : G.allocator a = false := by simp [Exec.allocator, Exec.tcgen05, *]) : G.CausalPo a b := by
  obtain ⟨-, -, -, -, hro, -⟩ := hx
  exact ⟨Prog.po_own hro ha hb h, hn, .inl hk⟩

/-- **A thread event's CTA** is its thread's. -/
theorem Prog.Executes.own_cta (hx : P.Executes runs G) {e : E} {t : Th} {r : Th × Nat} {k : Nat} {x : Ev L}
    (he : G.ev e = .own t r k x) : G.ctaOf e = P.cta t := by
  obtain ⟨-, -, -, -, -, hcta, -⟩ := hx
  simp [Exec.ctaOf, Exec.thOf, he, hcta]

/-- **The execution's state spaces** are the program's. -/
theorem Prog.Executes.space (hx : P.Executes runs G) : G.space = P.space := by
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx; exact hsp

/-- **An initial value** is the program's. -/
theorem Prog.Executes.initial_value (hx : P.Executes runs G) {e : E} {l : L} {v : Val} (he : G.ev e = .init l v) :
    v = P.init l := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  have h := hn e
  rw [he] at h
  cases hnm : name e with
  | init l' =>
    have hpair : l' = l ∧ P.init l' = v := by simpa [Prog.evAt, hnm, Event.mapE] using h
    obtain ⟨rfl, hv⟩ := hpair
    exact hv.symm
  | own t i k j => simp [Prog.evAt, hnm, Event.mapE, Option.map_eq_some_iff] at h
  | unit t i j => simp [Prog.evAt, hnm, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

/-- The runs start no unit where every record of every thread has none. -/
theorem no_unit_of {runs : Th → List (StepOut L)} (h : ∀ t, ∀ r ∈ runs t, r.unit = []) :
    ∀ (t : Th) (i : Nat) (r : StepOut L), (runs t)[i]? = some r → r.unit = [] :=
  fun t _ r hr => h t r (List.mem_of_getElem? hr)

/-! ## An execution of the runs as far as its events go -/

/-- Renaming twice is renaming once. -/
theorem Event.mapE_mapE {I : Ids} {E E' E'' : Type} (g : E → E') (f : E' → E'') (x : Event I E) :
    (x.mapE g).mapE f = x.mapE (f ∘ g) := by
  cases x with
  | init => rfl
  | own => rfl
  | unit i b => obtain ⟨fp, op⟩ := b; cases op <;> rfl

/-- **An execution of the runs as far as its events go**: `Prog.Executes` but for its coverage, which holds here only
of the events a later event of their thread waits for by acquiring (a blocking acquire before it in its thread,
`Exec.Enables`'s first arm). An execution of the runs is one (`Prog.Executes.upTo`), and so is a hang's execution of the
events done (`Exec.HangAt`'s `RestrictsTo`, `Prog.Executes.performs`), so what a kernel proves of every such execution holds
in its hangs. -/
def Prog.ExecutesUpTo {host : HostProgram Clu L} (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) {E : Type} (G : Exec (ids Th Cta Clu L host) E) :
    Prop :=
  ∃ name : E → Name Th L, Function.Injective name ∧
    (∀ e t i k j, name e = .own t i k j → ∀ i' k' j' fp a, (i' < i ∨ (i' = i ∧ k' < k)) →
      ownAt runs t i' k' j' = some (.acc ⟨fp, a⟩) → a.blocks = true → a.acq = true → ∃ e', name e' = .own t i' k' j') ∧
    (∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) ∧ (G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) ∧
    G.cta = P.cta ∧ G.clu = P.clu ∧ G.space = P.space ∧ G.home = P.home ∧ G.answer = P.answer

theorem Prog.Executes.upTo (hx : P.Executes runs G) : P.ExecutesUpTo runs G := by
  obtain ⟨name, hinj, hcov, hn, hrest⟩ := hx
  exact ⟨name, hinj, fun _ t _ _ _ _ i' k' j' fp a _ hm _ _ => hcov (.own t i' k' j') (by simp [Prog.evAt, hm]),
    hn, hrest⟩

/-- **A hang's events done are executed as far as they go**: where `X` executes the runs and `H` performs the events
`D`, each thread's up to where it waits (`Exec.HangAt`), `H` executes the runs as far as its events go. -/
theorem Prog.Executes.performs (hx : P.Executes runs G) {D : E → Prop}
    (hD : ∀ a e, D e → G.po a e → D a) {H : Exec (ids Th Cta Clu L host) {e // D e}} (hp : G.RestrictsTo D H) :
    P.ExecutesUpTo runs H := by
  obtain ⟨name, hinj, hcov, hn, hro, hcta, hclu, hsp, hhome, hans⟩ := hx
  obtain ⟨hev, hro', hcta', hclu', hsp', hhome', hans'⟩ := hp
  have hn' : ∀ x : {e // D e}, P.evAt runs (name x.1) = some ((H.ev x).mapE fun y => name y.1) := fun x => by
    rw [hn, ← hev x, Event.mapE_mapE]; rfl
  refine ⟨fun x => name x.1, fun x y h => Subtype.ext (hinj h), ?_, hn', by rw [hro', hro], by rw [hcta', hcta],
    by rw [hclu', hclu], by rw [hsp', hsp], by rw [hhome', hhome], by rw [hans', hans]⟩
  intro x t i k j hx i' k' j' fp a hpos hm hb ha
  obtain ⟨e', he'⟩ := hcov (.own t i' k' j') (by simp [Prog.evAt, hm])
  replace hx : name x.1 = .own t i k j := hx
  have hx1 := hn x.1
  rw [hx] at hx1
  obtain ⟨y, hy⟩ : ∃ y, ownAt runs t i k j = some y := by
    cases h : ownAt runs t i k j with
    | none => simp [Prog.evAt, h] at hx1
    | some y => exact ⟨y, rfl⟩
  have hex := Prog.ev_own hn hx hy
  have hee' := Prog.ev_own hn he' hm
  exact ⟨⟨e', hD e' x.1 x.2 (Prog.po_own hro hee' hex hpos)⟩, he'⟩

namespace Prog.ExecutesUpTo

variable (hx : P.ExecutesUpTo runs G)
include hx

/-- **A blocking acquire before an event of its thread** is an event. -/
theorem own_event (hu : ∀ (t : Th) (i : Nat) (r : StepOut L), (runs t)[i]? = some r → r.unit = []) {e : E} {t : Th}
    {i k : Nat} {x : Ev L} (he : G.ev e = .own t (t, i) k x) {i' k' j' : Nat} {fp : List L} {a : Op Empty .thread}
    (hpos : i' < i ∨ (i' = i ∧ k' < k)) (hm : ownAt runs t i' k' j' = some (.acc ⟨fp, a⟩)) (hb : a.blocks = true)
    (ha : a.acq = true) : ∃ e', G.ev e' = .own t (t, i') k' (.acc ⟨fp, a⟩) := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  rcases Prog.name_cases hn hu e with ⟨l, -, h⟩ | ⟨t', i'', k'', j, x', hnm, -, h⟩
  · rw [he] at h; cases h
  rw [he] at h
  obtain ⟨rfl, h2, rfl, rfl⟩ := Event.own.inj h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h2
  obtain ⟨e', he'⟩ := hcov e t i k j hnm i' k' j' fp a hpos hm hb ha
  exact ⟨e', Prog.ev_own hn he' hm⟩

/-- Program order between two of a thread's accesses of one kind (`Prog.Executes.access_order`). -/
theorem access_order {a b : E} {t : Th} {i i' k k' : Nat} {fp fp' : List L} {x y : Op Empty .thread}
    (ha : G.ev a = .own t (t, i) k (.acc ⟨fp, x⟩)) (hb : G.ev b = .own t (t, i') k' (.acc ⟨fp', y⟩))
    (h : i < i' ∨ (i = i' ∧ k < k'))
    (hk : G.tcgen05 a = G.tcgen05 b := by simp [Exec.tcgen05, *])
    (hn : G.allocator a = false := by simp [Exec.allocator, Exec.tcgen05, *]) : G.CausalPo a b := by
  obtain ⟨-, -, -, -, hro, -⟩ := hx
  exact ⟨Prog.po_own hro ha hb h, hn, .inl hk⟩

/-- A thread event's CTA is its thread's (`Prog.Executes.own_cta`). -/
theorem own_cta {e : E} {t : Th} {r : Th × Nat} {k : Nat} {x : Ev L} (he : G.ev e = .own t r k x) :
    G.ctaOf e = P.cta t := by
  obtain ⟨-, -, -, -, -, hcta, -⟩ := hx
  simp [Exec.ctaOf, Exec.thOf, he, hcta]

/-- The execution's state spaces are the program's (`Prog.Executes.space`). -/
theorem space : G.space = P.space := by
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx; exact hsp

/-- An initial value is the program's (`Prog.Executes.initial_value`). -/
theorem initial_value {e : E} {l : L} {v : Val} (he : G.ev e = .init l v) : v = P.init l := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  have h := hn e
  rw [he] at h
  cases hnm : name e with
  | init l' =>
    have hpair : l' = l ∧ P.init l' = v := by simpa [Prog.evAt, hnm, Event.mapE] using h
    obtain ⟨rfl, hv⟩ := hpair
    exact hv.symm
  | own t i k j => simp [Prog.evAt, hnm, Event.mapE, Option.map_eq_some_iff] at h
  | unit t i j => simp [Prog.evAt, hnm, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

/-- **Thread events are finitely many**: the thread events with a property are a finite set (each is named by its
position, of finitely many). -/
theorem finite_own [Finite Th] {Q : E → Prop} (hQ : ∀ a, Q a → ∃ t r k x, G.ev a = .own t r k x) :
    {a | Q a}.Finite := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  have hS : (⋃ t : Th, (fun q : Nat × Nat × Nat × Ev L => (Name.own t q.1 q.2.1 q.2.2.1 : Name Th L)) ''
      {q | q ∈ positions (runs t)}).Finite :=
    Set.finite_iUnion fun t => (List.finite_toSet _).image _
  refine (hS.preimage hinj.injOn).subset fun a ha => ?_
  obtain ⟨t, r, k, x, he⟩ := hQ a ha
  obtain ⟨i, j, rfl, hnm, hj⟩ := Prog.own_name hn he
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨t, (i, k, j, x), ownAt_mem hj, hnm.symm⟩

/-- **Program order between two of a thread's events** is the order of their positions. -/
theorem po_at {a b : E} (hpo : G.po a b) {t t' : Th} {i i' k k' : Nat} {x y : Ev L}
    (ha : G.ev a = .own t (t, i) k x) (hb : G.ev b = .own t' (t', i') k' y) :
    t = t' ∧ (i < i' ∨ (i = i' ∧ k < k')) := by
  obtain ⟨-, -, -, -, hro, -⟩ := hx
  obtain ⟨t1, r, r', k1, k1', x1, y1, h1, h2, h⟩ := hpo
  rw [ha, Event.own.injEq] at h1
  rw [hb, Event.own.injEq] at h2
  obtain ⟨rfl, rfl, rfl, -⟩ := h1
  obtain ⟨rfl, rfl, rfl, -⟩ := h2
  rw [hro] at h
  rcases h with ⟨-, h⟩ | ⟨h, h'⟩
  · exact ⟨rfl, .inl h⟩
  · exact ⟨rfl, .inr ⟨congrArg Prod.snd h, h'⟩⟩

end Prog.ExecutesUpTo

/-- Program order is transitive when records are ordered by position. -/
theorem Prog.po_trans (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b e : E}
    (h1 : G.po a b) (h2 : G.po b e) : G.po a e := by
  obtain ⟨t, r, r', k, k', x, y, ha, hb, h1⟩ := h1
  obtain ⟨t', s, s', j, j', x', z, hb', he, h2⟩ := h2
  rw [hb] at hb'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj hb'
  refine ⟨t, r, s', k, j', x, z, ha, he, ?_⟩
  simp only [hro] at h1 h2 ⊢
  rcases h1 with ⟨h1a, h1b⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨rfl, h2⟩
  · exact .inl ⟨h1a.trans h2a, h1b.trans h2b⟩
  · exact .inl ⟨h1a, h1b⟩
  · exact .inl ⟨h2a, h2b⟩
  · exact .inr ⟨rfl, h1.trans h2⟩

theorem Prog.ExecutesUpTo.po_trans (hx : P.ExecutesUpTo runs G) {a b e : E}
    (h1 : G.po a b) (h2 : G.po b e) : G.po a e := by
  obtain ⟨-, -, -, -, hro, -⟩ := hx
  exact Prog.po_trans hro h1 h2

/-- What precedes a done event of a hang in its thread is done (`Exec.HangAt.before`). -/
theorem Prog.Executes.before (hx : P.Executes runs G) {D : E → Prop} (hh : G.HangAt D) :
    ∀ a e, D e → G.po a e → D a := hh.before fun _ _ _ => hx.upTo.po_trans

theorem Exec.CommitsBetween.po {bulk k} {j b : E} (hc : G.CommitsBetween bulk j b k)
    (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) : G.po j b := by
  induction k generalizing j with
  | zero => exact hc
  | succ k ih =>
    obtain ⟨c,hp,_,hr⟩ := hc
    exact Prog.po_trans hro hp (ih hr)

end Lachesis
