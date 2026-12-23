import Tools.Audit
import Tools.Extend

/-!
# The proved check of a run the search found

The search (`Search.lean`) is unproved. What it finds is handed to this check as data, a witness (`Witness`), and the
check answers yes or no. The following theorems, proved once, state what a yes means in the model's own terms:
* `admits`: the witness gives runs of the program (`Prog.Runs`), complete (`Prog.Complete`), with an admitted
  execution of them (`Prog.Executes`, `Exec.Admitted`). Each answer a litmus line names is the event at its position
  (`ownAt`), and each final cell's bytes return its value from their coherence-last writes (`Exec.Returns`, as the
  audit reads a final condition, `Audit.finalHolds`).
* `not_safe`: the program is not safe (`Prog.Safe`), by one of four claims (`Claim`): something wrong in runs stopped
  anywhere (`Exec.Wrong`), a fault at the end of complete runs (`Exec.Faulty`), a thread left where no step is valid
  (`Prog.Undefined`), or a hang (`Prog.Hangs`).
* `undefined_of_failure`: for a failure with effects past a failed step, the ordinary prefixes really reach the
  failure and the execution with the later effects is admitted (`Prog.Undefined`).

A no proves nothing: the search missed, the search and the model disagree, or the model is wrong. Compiled into
`evtchk`, a yes trusts Lean's compiler, as `native_decide` does; in a proof it is `not_safe w c (by native_decide)`.

* **A witness** is each thread's steps, each its line's instruction and the choice its step takes (`Pick`), and
  reads-from, coherence and the Fence-SC order over events named by their positions in the runs (`Name`, the model's
  own naming, `Prog.evAt`).
* **The runs** are the steps run through `step` itself (`runOf`). Each step is `Valid` by `Valid`'s definition
  (`valid_of_stepAt`), so a run is a `Run` (`run_of`).
* **The execution** is built from the runs (`exec`). Its events are the runs' positions over the locations it lists,
  those the runs touch and the witness's own (`Witness.xs`), each the event `evAt` gives there (`positions`: every
  position `evAt` gives but the initial values of locations not listed, `mem_positions`). Its locations are the listed
  ones (`Locs`), so the audit can decide it. Its reads-from, coherence and Fence-SC order are the witness's; a name the
  runs lack refuses the witness (`named`). With every other location's initial value added (`execAll`, `Exec.extend`)
  it is an execution of the runs (`executes`), and every judgment decided of it holds there (`Exec.Ext`,
  `Tools/Extend.lean`). The claims are stated of that execution.
* **What is decided** is the model's definitions themselves, through the audit's instances (`Tools/Audit.lean`, each
  derived by unfolding a definition) over the audit's tables (`Audit.withTables`). The check's own parts are bounded
  forms of quantifiers over unbounded types, each proved in the direction a yes needs: the positions, `Met`'s meetings
  (`metB`), `Scheduled`'s and `Complete`'s cancellations (`schedB`, `completeB`), a state with no valid step
  (`stuckAt`), and a hang's waiting values (`Audit.WaitsAmong`).
* **A run is judged once** (`Witness.judge`, `Judged`): its base (the steps, the names, `Met`, `Scheduled`), its
  execution's verdict (`verdict`) and whether its runs are complete. Every claim on the run reads that judgment
  (`Judged.bad`, `Judged.outcome`). The verdict also carries what the runner prints: the faults that hold and the
  racing pairs (`Audit.RacePair`, from `Exec.RaceAt`).
-/

namespace Lachesis

namespace Cert

open Lachesis.Audit

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {R L : Type} [DecidableEq R]

/-! ## Runs from choices -/

theorem valid_of_stepAt {env : Env R L} {s s' : TState R} {r : StepOut L} {p : Pick R}
    (h : stepAt env s p = some (r, s')) : Valid env s r s' := by
  unfold stepAt at h
  unfold Valid
  split at h
  next g i hc =>
    rw [hc]
    split_ifs at h with hi
    exact ⟨_, h⟩
  next => simp at h

private def replay {A : Type} (take : TState R → A → Option (StepOut L × TState R)) :
    TState R → List A → Option (List (StepOut L) × TState R)
  | s, [] => some ([], s)
  | s, p :: ps => match take s p with
    | some (r, s') => (replay take s' ps).map fun (rs, s'') => (r :: rs, s'')
    | none => none

private theorem replay_of {A : Type} {take : TState R → A → Option (StepOut L × TState R)}
    {next : TState R → StepOut L → TState R → Prop}
    (ok : ∀ {s p r s'}, take s p = some (r, s') → next s r s') :
    ∀ {s : TState R} {ps : List A} {rs : List (StepOut L)} {s' : TState R},
      replay take s ps = some (rs, s') → RunBy next s rs s'
  | s, [], rs, s', h => by
    simp only [replay, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | s, p :: ps, rs, s', h => by
    unfold replay at h
    split at h
    next r s₁ hs =>
      obtain ⟨⟨rs', s''⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨s₁, ok hs, replay_of (next := next) (take := take) ok h1⟩
    next => simp at h

/-- The run of steps `ps` from `s`, giving its records and final state. -/
def runOf (env : Env R L) := replay (stepAt env)

theorem run_of {env : Env R L} {s : TState R} {ps : List (Pick R)} {rs : List (StepOut L)} {s' : TState R}
    (h : runOf env s ps = some (rs, s')) : Run env s rs s' :=
  replay_of valid_of_stepAt h

/-! ## The witness and its runs -/

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] [FinEnum Th]

/-- **A witness**: each thread's steps, and reads-from (write, byte, read), coherence and the Fence-SC order over events
named by their positions in the runs; and locations whose initial values the execution lists beside the ones the runs
touch (a final cell's bytes no run touches). -/
structure Witness (Th L R : Type) where
  steps : Th → List (Pick R)
  rf : List (Name Th L × L × Name Th L)
  co : List (Name Th L × Name Th L)
  sc : List (Name Th L × Name Th L)
  locs : List L := []

variable {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host}

/-- A table of each thread's run and end state, by `FinEnum`'s numbering of the threads (`none`: its steps do not
run). -/
abbrev RunTab (Th L R : Type) : Type := Array (Option (List (StepOut L) × TState R))

/-- Each thread's run, computed once. -/
def Witness.tab (P : Prog Th Cta Clu L R host) (w : Witness Th L R) : RunTab Th L R :=
  Array.ofFn fun i : Fin (FinEnum.card Th) =>
    let t := (FinEnum.equiv (α := Th)).symm i; runOf (P.env t) (P.env t).start (w.steps t)

/-- Thread `t`'s entry of a run table. -/
def runIn (T : RunTab Th L R) (t : Th) : Option (List (StepOut L) × TState R) := (T[(FinEnum.equiv t).val]?).join

/-- The runs a table holds (a thread whose steps do not run has none; `ran` rules it out). -/
def runsIn (T : RunTab Th L R) (t : Th) : List (StepOut L) := ((runIn T t).map (·.1)).getD []

/-- Every thread's steps run. -/
def ran (T : RunTab Th L R) : Bool := (FinEnum.toList Th).all fun t => (runIn T t).isSome

theorem run_runs {w : Witness Th L R} (h : ran (w.tab P) = true) (t : Th) :
    ∃ s, runIn (w.tab P) t = some (runsIn (w.tab P) t, s) ∧ Run (P.env t) (P.env t).start (runsIn (w.tab P) t) s := by
  have hr : runIn (w.tab P) t = runOf (P.env t) (P.env t).start (w.steps t) := by simp [runIn, Witness.tab]
  simp only [ran, List.all_eq_true, FinEnum.mem_toList, true_implies] at h
  obtain ⟨⟨rs, s⟩, hrs⟩ := Option.isSome_iff_exists.1 (h t)
  refine ⟨s, by simp [runsIn, hrs], ?_⟩
  simp only [runsIn, hrs, Option.map_some, Option.getD_some]
  exact run_of (hr ▸ hrs)

/-! ## An execution with every location's initial value -/

section Extend

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Inhabited A] [Inhabited B] {hA : HostProgram Clu A} {hB : HostProgram Clu B}

/-- `G` over every location of `B`: its events and locations sent by `f`, with the initial value (`init`) of each
location outside `f`'s image added; its layout `space` and `home`. -/
def _root_.Lachesis.Exec.extend {E : Type} (G : Exec (ids Th Cta Clu A hA) E) (f : A → B) (init : B → Val)
    (space : B → Space) (home : B → Cta) : Exec (ids Th Cta Clu B hB) (E ⊕ {b : B // ∀ a, f a ≠ b}) where
  ev
    | .inl e => (G.ev e).mapL .inl f
    | .inr b => .init b.1 (init b.1)
  ro := G.ro
  rf w l r := ∃ w₀ l₀ r₀, w = .inl w₀ ∧ l = f l₀ ∧ r = .inl r₀ ∧ G.rf w₀ l₀ r₀
  co a b := ∃ a₀ b₀, a = .inl a₀ ∧ b = .inl b₀ ∧ G.co a₀ b₀
  sc a b := ∃ a₀ b₀, a = .inl a₀ ∧ b = .inl b₀ ∧ G.sc a₀ b₀
  cta := G.cta
  clu := G.clu
  space := space
  home := home
  answer := G.answer

theorem _root_.Lachesis.Exec.extend_ev_inl {E : Type} (G : Exec (ids Th Cta Clu A hA) E) (f : A → B) (init : B → Val)
    (space : B → Space) (home : B → Cta) (e : E) : (G.extend (hB := hB) f init space home).ev (.inl e) = (G.ev e).mapL .inl f :=
  rfl

/-- `G.extend` extends `G` (`Exec.Ext`), where `f` is one-to-one and the layout and the launches `G`'s on `f`'s image.
-/
theorem _root_.Lachesis.Exec.ext_extend {E : Type} {G : Exec (ids Th Cta Clu A hA) E} {f : A → B} {init : B → Val}
    {space : B → Space} {home : B → Cta} (hf : Function.Injective f) (hs : ∀ a, space (f a) = G.space a)
    (hh : ∀ a, home (f a) = G.home a) (host : HostProgram.Ext hA hB f) :
    Exec.Ext G (G.extend (hB := hB) f init space home) Sum.inl f where
  g_inj := Sum.inl_injective
  f_inj := hf
  ev _ := rfl
  other := by
    rintro (e | b) hx
    · exact absurd rfl (hx e)
    · refine ⟨b.1, init b.1, rfl, b.2, ?_⟩
      have hx (x : Ev A) : (x.mapL f).fp = x.fp.map f := by cases x <;> rfl
      rintro (e | b') hy
      · have hm := host.mapped
        simp only [Exec.In, Exec.fp, Exec.extend] at hy
        revert hm hy
        cases hA.mapped <;> cases hB.mapped <;> rintro hy ⟨⟩ <;> cases he : G.ev e <;>
          simp only [he, Event.mapL, hx, List.mem_singleton, List.mem_map] at hy
        all_goals first
          | exact (b.2 _ hy.symm).elim
          | exact hy.elim fun l h => (b.2 l h.2).elim
          | rename_i r _ _ _ _
            obtain ⟨_, ⟨l, -, rfl⟩, hl⟩ := hy
            exact (b.2 _ (by rw [← hl, r])).elim
          | rename_i r _ _
            obtain ⟨_, ⟨l, -, rfl⟩, hl⟩ := hy
            exact (b.2 _ (by rw [← hl, r])).elim
      · simp only [Exec.In, Exec.fp, Exec.extend, List.mem_singleton] at hy
        exact congrArg Sum.inr (Subtype.ext hy.symm)
  rf _ _ _ := Iff.rfl
  co _ _ := Iff.rfl
  sc _ _ := Iff.rfl
  ro := rfl
  cta := rfl
  clu := rfl
  space := hs
  home := hh
  answer := rfl
  host := host

end Extend

/-! ## The execution of the runs -/

/-- The locations the runs' events touch, each thread's own and its units'. -/
def touched (runs : Th → List (StepOut L)) : List L :=
  (FinEnum.toList Th).flatMap fun t => (runs t).flatMap fun r =>
    r.own.flatten.flatMap Ev.fp ++ r.unit.flatten.flatMap (·.fp)

/-- **The locations an execution lists**, each once, `default` among them. The list is computed once per check and the
type of the execution's locations (`Locs`) is read off it, so the audit, which rebuilds the type's enumeration wherever
it enumerates, does not recompute the list. -/
structure Listed (L : Type) [Inhabited L] where
  locs : List L
  nodup : locs.Nodup
  dflt : default ∈ locs

/-- `default` and `xs`, each once. -/
def Listed.of (xs : List L) : Listed L := ⟨(default :: xs).dedup, List.nodup_dedup _, List.mem_dedup.2 List.mem_cons_self⟩

/-- Those locations as a type, the one the audit decides an execution over. -/
abbrev Locs (xs : Listed L) : Type := {l // l ∈ xs.locs}

instance (xs : Listed L) : Inhabited (Locs xs) := ⟨⟨default, xs.dflt⟩⟩

/-- Those locations numbered by their place in the list, the place's location read off an array (the audit enumerates
the locations at each quantifier over them). -/
instance (xs : Listed L) : FinEnum (Locs xs) :=
  let ls := xs.locs.attach
  let a := ls.toArray
  have hn : ls.Nodup := xs.nodup.attach
  { card := ls.length
    equiv := { toFun := fun x => ⟨ls.idxOf x, List.idxOf_lt_length_iff.2 (List.mem_attach _ x)⟩
               invFun := fun i => a[i.val]'(by simp [a])
               left_inv := fun x => by simp [a, ls]
               right_inv := fun i => by ext; simp [a, hn.idxOf_getElem] } }

/-- The locations whose initial values the execution of `w`'s runs `runs` lists: `w`'s own and every one the runs
touch. -/
def Witness.xs (w : Witness Th L R) (runs : Th → List (StepOut L)) : Listed L := .of (w.locs ++ touched runs)

/-- A location as one listed (`default` for one not listed, which `evOk` rules out). -/
def toLocs (xs : Listed L) (l : L) : Locs xs := if h : l ∈ xs.locs then ⟨l, h⟩ else default

/-- The launches over the locations listed. -/
def over (host : HostProgram Clu L) (xs : Listed L) : HostProgram Clu (Locs xs) :=
  { host with mapped := host.mapped.map fun f l => (toLocs xs (f l.1).1, (f l.1).2) }

/-- The byte each listed location names is listed. -/
def mapsIn (host : HostProgram Clu L) (xs : Listed L) : Prop := ∀ f ∈ host.mapped, ∀ l ∈ xs.locs, (f l).1 ∈ xs.locs

instance (host : HostProgram Clu L) (xs : Listed L) : Decidable (mapsIn host xs) := by unfold mapsIn; infer_instance

theorem over_ext {host : HostProgram Clu L} {xs : Listed L} (h : mapsIn host xs) : HostProgram.Ext (over host xs) host Subtype.val := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold mapsIn at h
  rcases hm : host.mapped with _ | f <;> simp only [over, hm, Option.map_none, Option.map_some]
  exacts [.none, .some fun l => by simp [toLocs, h f hm l.1 l.2]]

/-- Every position of the runs over the locations `xs` (`Name`): each listed location's initial value, then each
thread's events, record by record, its own stage by stage, then each unit's. -/
def positions (xs : Listed L) (runs : Th → List (StepOut L)) : List (Name Th L) :=
  (xs.locs).map .init ++ (FinEnum.toList Th).flatMap fun t => (runs t).zipIdx.flatMap fun (r, i) =>
    (r.own.zipIdx.flatMap fun (es, k) => (List.range es.length).map (.own t i k)) ++
    (r.unit.zipIdx.flatMap fun (bs, u) => (List.range bs.length).map (.unit t i u))

theorem mem_ownAt {xs : Listed L} {runs : Th → List (StepOut L)} {t : Th} {i k j : Nat} {e : Ev L}
    (h : ownAt runs t i k j = some e) : Name.own t i k j ∈ positions xs runs := by
  simp only [positions, List.mem_append, List.mem_map, FinEnum.mem_toList, true_and, List.mem_flatMap,
    List.mem_range]
  simp only [ownAt, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, es, hes, hj⟩ := h
  exact .inr ⟨t, (r, i), List.mem_zipIdx_iff_getElem?.2 hr,
    Or.inl ⟨(es, k), List.mem_zipIdx_iff_getElem?.2 hes, j, (List.getElem?_eq_some_iff.1 hj).1, by simp⟩⟩

theorem init_mem {xs : Listed L} {runs : Th → List (StepOut L)} {l : L} :
    Name.init l ∈ positions xs runs ↔ l ∈ xs.locs := by
  simp [positions]

/-- Every position `evAt` gives is listed, but the initial values of locations not listed. -/
theorem mem_positions {xs : Listed L} {runs : Th → List (StepOut L)} {n : Name Th L} (h : (P.evAt runs n).isSome)
    (hn : ∀ l, n = .init l → l ∈ xs.locs) : n ∈ positions xs runs := by
  cases n with
  | init l => exact init_mem.2 (hn l rfl)
  | own t i k j =>
    simp only [Prog.evAt, Option.isSome_map, Option.isSome_iff_exists] at h
    exact mem_ownAt h.choose_spec
  | unit t i u j =>
    simp only [positions, List.mem_append, List.mem_map, FinEnum.mem_toList, true_and, List.mem_flatMap,
      List.mem_range]
    simp only [Prog.evAt, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, r, hr, b, ⟨bs, hbs, hj⟩, -⟩ := h
    exact .inr ⟨t, (r, i), List.mem_zipIdx_iff_getElem?.2 hr,
      Or.inr ⟨(bs, u), List.mem_zipIdx_iff_getElem?.2 hbs, j, (List.getElem?_eq_some_iff.1 hj).1, by simp⟩⟩

/-- The execution's events: the listed positions, numbered. -/
abbrev Ev' (ps : List (Name Th L)) : Type := Fin ps.length

/-- A position's number (`0` for one not listed, which `named` and `evOk` rule out where it matters). -/
def idxOf (ps : List (Name Th L)) (n : Name Th L) : Nat := ps.idxOf n

def toEv (ps : List (Name Th L)) (h : 0 < ps.length) (n : Name Th L) : Ev' ps :=
  if h' : ps.idxOf n < ps.length then ⟨_, h'⟩ else ⟨0, h⟩

/-- The tables of the witness's relations over event numbers: each read's sources (byte, write), coherence, Fence-SC. -/
structure Tabs (L : Type) where
  rf : Array (List (L × Nat))
  co : Array (Array Bool)
  sc : Array (Array Bool)

def Tabs.of (ps : List (Name Th L)) (w : Witness Th L R) : Tabs L :=
  let n := ps.length
  let mat := fun (xs : List (Name Th L × Name Th L)) =>
    xs.foldl (fun (m : Array (Array Bool)) (a, b) => m.modify (idxOf ps a) (·.setIfInBounds (idxOf ps b) true))
      (Array.replicate n (Array.replicate n false))
  { rf := w.rf.foldl (fun (t : Array (List (L × Nat))) (a, l, b) => t.modify (idxOf ps b) ((l, idxOf ps a) :: ·))
      (Array.replicate n []), co := mat w.co, sc := mat w.sc }

/-- Every name the witness's relations give is a position of the runs. -/
def named (ps : List (Name Th L)) (w : Witness Th L R) : Bool :=
  w.rf.all (fun (a, _, b) => ps.contains a && ps.contains b) && (w.co ++ w.sc).all fun (a, b) => ps.contains a && ps.contains b

/-- **The execution of the runs over the locations `xs`**: its events the positions `ps` (`evAt`'s event there, its
references renumbered, its locations listed), its runs and layout the program's, its reads-from, coherence and Fence-SC
order the tables'. -/
def exec (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L))
    (h : 0 < ps.length) (T : Tabs L) : Exec (ids Th Cta Clu (Locs xs) (over host xs)) (Ev' ps) :=
  let evs : Array (Event (ids Th Cta Clu (Locs xs) (over host xs)) (Ev' ps)) := Array.ofFn fun e : Ev' ps =>
    ((P.evAt runs ps[e]).getD (.init default (.num 0))).mapL (toEv ps h) (toLocs xs)
  { ev := fun e => evs[e.val]'(by simp [evs])
    ro := fun a b => a.1 = b.1 ∧ a.2 < b.2
    rf := fun w l r => (T.rf.getD r.val []).contains (l.val, w.val) = true
    co := fun a b => (T.co.getD a.val #[]).getD b.val false = true
    sc := fun a b => (T.sc.getD a.val #[]).getD b.val false = true
    cta := P.cta, clu := P.clu, space := fun l => P.space l.val, home := fun l => P.home l.val, answer := P.answer }

section ExecInst
variable (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L)) (h : 0 < ps.length)
  (T : Tabs L)
instance : DecidableRel (exec P runs xs ps h T).ro := fun a b => inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2 < b.2))
instance : ∀ w l r, Decidable ((exec P runs xs ps h T).rf w l r) := fun _ _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (exec P runs xs ps h T).co := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel (exec P runs xs ps h T).sc := fun _ _ => inferInstanceAs (Decidable (_ = true))
end ExecInst

/-- Each position's event exists, and its references to events are positions listed (a unit's issue, a copy's
source) and its locations locations listed. -/
def evOk (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L))
    (h : 0 < ps.length) : Prop :=
  ∀ e : Ev' ps, ((P.evAt runs ps[e]).map fun x => (x.mapL (hB := over host xs) (toEv ps h) (toLocs xs)).mapL (fun n => ps[n]) Subtype.val) =
    P.evAt runs ps[e] ∧ (P.evAt runs ps[e]).isSome

instance (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L))
    (h : 0 < ps.length) : Decidable (evOk P runs xs ps h) := by unfold evOk; infer_instance

/-- **The execution of the runs over every location**: `exec`'s, with the initial value of each location it does not
list (`Exec.extend`). -/
abbrev execAll (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L))
    (h : 0 < ps.length) (T : Tabs L) :
    Exec (ids Th Cta Clu L host) (Ev' ps ⊕ {l : L // ∀ a : Locs xs, a.val ≠ l}) :=
  (exec P runs xs ps h T).extend Subtype.val P.init P.space P.home

/-- `execAll` extends `exec` (`Exec.Ext`), so every judgment the audit decides of `exec` holds of it. -/
theorem ext_all (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (xs : Listed L) (ps : List (Name Th L))
    (h : 0 < ps.length) (T : Tabs L) (hm : mapsIn host xs) :
    Exec.Ext (exec P runs xs ps h T) (execAll P runs xs ps h T) Sum.inl Subtype.val :=
  Exec.ext_extend Subtype.val_injective (fun _ => rfl) (fun _ => rfl) (over_ext hm)

/-- **`execAll` is an execution of the runs** (`Prog.Executes`), where the positions are every position over the
locations listed, each once, and every event's references and locations are listed. -/
theorem executes (xs : Listed L) (runs : Th → List (StepOut L)) (h : 0 < (positions xs runs).length) (T : Tabs L)
    (hnd : (positions xs runs).Nodup) (hev : evOk P runs xs (positions xs runs) h) :
    P.Executes runs (execAll P runs xs (positions xs runs) h T) := by
  set ps := positions xs runs
  refine ⟨Sum.elim (fun e => ps[e]) fun l => .init l.1, ?_, fun n hn => ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (a | ⟨l, hl⟩) (b | ⟨l', hl'⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab))
    · have hm : ps[a] ∈ ps := List.getElem_mem a.2
      rw [hab] at hm
      exact absurd rfl (hl' ⟨l', init_mem.1 hm⟩)
    · have hm : ps[b] ∈ ps := List.getElem_mem b.2
      rw [← hab] at hm
      exact absurd rfl (hl ⟨l, init_mem.1 hm⟩)
    · cases hab; rfl
  · by_cases hl : ∀ l, n = .init l → l ∈ xs.locs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_positions hn hl)
      exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · push Not at hl
      obtain ⟨l, rfl, hl⟩ := hl
      exact ⟨.inr ⟨l, fun a ha => hl (ha ▸ a.2)⟩, rfl⟩
  · rintro (e | ⟨l, hl⟩)
    · obtain ⟨hmap, hsome⟩ := hev e
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
      rw [Sum.elim_inl, hx, Exec.extend_ev_inl, Event.mapE_mapL]
      rw [hx] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      simp only [exec, Array.getElem_ofFn, hx, Option.getD_some]
      exact congrArg some hmap.symm
    · rfl

/-! ## The warp instances, the scheduler and completion, read off the runs -/

/-- The meetings of the runs: each with its thread's lane, location, offer and instance. -/
def meets (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (ps : List (Name Th L)) :
    List (Fin 32 × L × Offer × Offers) :=
  ps.filterMap fun
    | .own t i k j => match ownAt runs t i k j with
      | some (.meet l o ins) => some ((P.env t).lane, l, o, ins)
      | _ => none
    | _ => none

/-- The offers lane `q` makes at location `l`. -/
def offers (ms : List (Fin 32 × L × Offer × Offers)) (l : L) (q : Fin 32) : List Offer :=
  ms.filterMap fun (q', l', o, _) => if l' = l ∧ q' = q then some o else none

/-- `Met`, bounded: every meeting's instance holds, at each lane, exactly the one offer that lane makes there. -/
def metB (ms : List (Fin 32 × L × Offer × Offers)) : Bool :=
  ms.all fun (_, l, _, ins) => (List.finRange 32).all fun q => match ins q with
    | none => (offers ms l q).isEmpty
    | some o => !(offers ms l q).isEmpty && (offers ms l q).all (· == o)

theorem mem_offers {xs : Listed L} {runs : Th → List (StepOut L)} {l : L} {q : Fin 32} {o : Offer} :
    o ∈ offers (meets P runs (positions xs runs)) l q ↔
      ∃ t i k j y, ownAt runs t i k j = some (.meet l o y) ∧ (P.env t).lane = q := by
  simp only [offers, meets, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨q', l', o', y, ⟨n, -, hn⟩, he⟩
    split_ifs at he with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases he
    cases n with
    | own t i k j =>
      simp only at hn
      split at hn
      next l'' o'' y'' hm =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hn
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hn
        exact ⟨t, i, k, j, y'', hm, rfl⟩
      next => cases hn
    | init => cases hn
    | unit => cases hn
  · rintro ⟨t, i, k, j, y, hy, rfl⟩
    exact ⟨(P.env t).lane, l, o, y, ⟨.own t i k j, mem_ownAt hy, by simp [hy]⟩, by simp⟩

theorem met_of {xs : Listed L} {runs : Th → List (StepOut L)} (h : metB (meets P runs (positions xs runs)) = true) :
    P.Met runs := by
  intro t i k j l x ins hown q o
  rw [← mem_offers (xs := xs)]
  have hm : ((P.env t).lane, l, x, ins) ∈ meets P runs (positions xs runs) :=
    List.mem_filterMap.2 ⟨.own t i k j, mem_ownAt hown, by simp [hown]⟩
  have hq := (List.all_eq_true.1 h) _ hm
  simp only [List.all_eq_true] at hq
  have hq := hq q (List.mem_finRange q)
  rcases hi : ins q with _ | o₀ <;> simp only [hi] at hq
  · simp only [List.isEmpty_iff] at hq
    simp [hq]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hq
    obtain ⟨hne, hall⟩ := hq
    constructor
    · rintro ⟨⟩
      obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil _ hne
      exact hall o' ho' ▸ ho'
    · intro ho
      rw [hall o ho]

/-- The runs' `try_cancel` issues: thread, record, position in stage 0, request. -/
def issues (runs : Th → List (StepOut L)) (ps : List (Name Th L)) : List (Th × Nat × Nat × Nat) :=
  ps.filterMap fun
    | .own t i 0 j => match ownAt runs t i 0 j with
      | some (.issue (.tryCancel r)) => some (t, i, j, r)
      | _ => none
    | _ => none

theorem mem_issues {xs : Listed L} {runs : Th → List (StepOut L)} {t : Th} {i j r : Nat} :
    (t, i, j, r) ∈ issues runs (positions xs runs) ↔ ownAt runs t i 0 j = some (.issue (.tryCancel r)) := by
  simp only [issues, List.mem_filterMap]
  constructor
  · rintro ⟨n, -, hn⟩
    split at hn
    next t' i' j' =>
      split at hn
      next r' hr => simp only [Option.some.injEq, Prod.mk.injEq] at hn; obtain ⟨rfl, rfl, rfl, rfl⟩ := hn; exact hr
      next => cases hn
    next => cases hn
  · intro hr
    exact ⟨.own t i 0 j, mem_ownAt hr, by simp [hr]⟩

/-- `Scheduled`, bounded: each issue's response one the launch gives, and a cancelling one cancelling a cluster no other
issue cancels and whose threads have no records. -/
def schedB (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) (is : List (Th × Nat × Nat × Nat)) : Bool :=
  is.all fun (t, i, _, r) => (P.answer r).isSome && match P.answer r with
    | some (some c) => is.all (fun (t', i', _, r') => !decide (P.answer r' = some (some c)) || decide (t' = t ∧ i' = i)) &&
        (FinEnum.toList Th).all (fun t' => !decide (P.clu (P.cta t') = c) || (runs t').isEmpty) &&
        decide (host.launch c = host.launch (P.clu (P.cta t)))
    | _ => true

theorem sched_of {xs : Listed L} {runs : Th → List (StepOut L)} (h : schedB P runs (issues runs (positions xs runs)) = true) :
    P.Scheduled runs := by
  simp only [schedB, List.all_eq_true, Bool.and_eq_true, Prod.forall] at h
  suffices H : ∀ t i c, P.Cancels runs t i c → host.launch c = host.launch (P.clu (P.cta t)) ∧
      (∀ t' i', P.Cancels runs t' i' c → t' = t ∧ i' = i) ∧ ∀ t', P.clu (P.cta t') = c → runs t' = [] from
    ⟨fun t i j r hr => (h t i j r (mem_issues.2 hr)).1, fun t i c hc => (H t i c hc).1, fun t i c hc => (H t i c hc).2⟩
  rintro t i c ⟨r, j, hr, hc⟩
  have h1 := (h t i j r (mem_issues.2 hr)).2
  simp only [hc, Bool.and_eq_true, List.all_eq_true, Prod.forall, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, FinEnum.mem_toList, true_implies, List.isEmpty_iff] at h1
  refine ⟨h1.2, fun t' i' ⟨r', j', hr', hc'⟩ => ?_, fun t' ht' => ?_⟩
  · exact (h1.1.1 t' i' j' r' (mem_issues.2 hr')).resolve_left (not_not.2 hc')
  · exact (h1.1.2 t').resolve_left (not_not.2 ht')

/-- `Complete`, bounded: each thread's run ends exited, or an issue cancelled its cluster. -/
def completeB (P : Prog Th Cta Clu L R host) (T : RunTab Th L R)
    (is : List (Th × Nat × Nat × Nat)) : Bool :=
  (FinEnum.toList Th).all fun t => ((runIn T t).map fun (_, s) => ((P.env t).code[s.pc]?).isNone ||
    is.any fun (_, _, _, r) => decide (P.answer r = some (some (P.clu (P.cta t))))).getD false

theorem complete_of {w : Witness Th L R} (hr : ran (w.tab P) = true)
    (h : completeB P (w.tab P) (issues (runsIn (w.tab P)) (positions (w.xs (runsIn (w.tab P))) (runsIn (w.tab P)))) =
      true) :
    P.Complete (runsIn (w.tab P)) := by
  intro t
  obtain ⟨s, hs, hrun⟩ := run_runs hr t
  refine ⟨s, hrun, ?_⟩
  simp only [completeB, List.all_eq_true, FinEnum.mem_toList, true_implies] at h
  have := h t
  simp only [hs, Option.map_some, Option.getD_some, Bool.or_eq_true, Option.isNone_iff_eq_none, List.any_eq_true,
    decide_eq_true_eq, Prod.exists] at this
  rcases this with he | ⟨t', i, j, r, hm, hc⟩
  · exact .inl he
  · exact .inr ⟨t', i, r, j, mem_issues.1 hm, hc⟩

/-! ## Deciding on an execution -/

section Verdict

variable {I : Ids} {E : Type} [FinEnum E] [FinEnum I.Th] [FinEnum I.Loc] [DecidableEq I.Th] [DecidableEq I.Rec] [DecidableEq I.Cta] [DecidableEq I.Clu]
  (G : Exec I E) [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]

instance [DecidableRel G.Cause] [DecidableRel G.BaseOrBefore] : Decidable G.Wrong := by unfold Exec.Wrong; infer_instance
instance [DecidableRel G.Cause] [DecidableRel G.BaseOrBefore] : Decidable G.Faulty := by unfold Exec.Faulty; infer_instance

/-- `of_decide_eq_true` at the instance the Boolean was computed with (a tabled one), found by unification. -/
theorem of_decide' {p : Prop} {inst : Decidable p} (h : @decide p inst = true) : p := @of_decide_eq_true p inst h

/-- `Admitted`, `Wrong` and `Faulty`, decided over the audit's tables (`Audit.withTables`), once; with what the runner
prints: the faults that hold, by the checker's names (`Check.Wit.faults`), and the racing pairs (`RacePair`). -/
def verdict : Bool × Bool × Bool × List String × List (E × E) := withTables G
  (decide G.Admitted, decide G.Wrong, decide G.Faulty,
    ([("race", decide G.Race), ("lifetime", decide G.OutsideLifetime), ("window", decide G.UnwaitedPhase),
      ("invalid", decide G.Invalid), ("nc", decide G.NcWritten), ("leftover", decide (∃ i, G.ReadsLeftover i)),
      ("leak", decide G.Leak), ("try_cancel", decide G.RetryCancel)].filter (·.2)).map (·.1),
    (FinEnum.toList E).flatMap fun a => (FinEnum.toList E).filterMap fun b =>
      if decide (RacePair G a b ∨ RacePair G b a) then some (a, b) else none)

theorem admitted_of (h : withTables G (decide G.Admitted) = true) : G.Admitted := by
  dsimp only [withTables] at h; exact of_decide' h
theorem wrong_of (h : withTables G (decide G.Wrong) = true) : G.Wrong := by
  dsimp only [withTables] at h; exact of_decide' h
theorem faulty_of (h : withTables G (decide G.Faulty) = true) : G.Faulty := by
  dsimp only [withTables] at h; exact of_decide' h

/-- A race, decided over the audit's tables alone (`Exec.Race`, a fault `wrong_of` does not name). -/
theorem race_of (h : withTables G (decide G.Race) = true) : G.Race := by dsimp only [withTables] at h; exact of_decide' h

end Verdict

/-! ## A witness's execution and what every claim checks -/

theorem positions_pos (xs : Listed L) (runs : Th → List (StepOut L)) : 0 < (positions xs runs).length :=
  List.length_pos_of_mem (init_mem.2 xs.dflt : Name.init default ∈ positions xs runs)

/-- The witness's execution, the one the check decides: its runs' over the locations listed (`exec`), its relations the
witness's. -/
abbrev Witness.G (P : Prog Th Cta Clu L R host) (w : Witness Th L R) :
    Exec (ids Th Cta Clu (Locs (w.xs (runsIn (w.tab P)))) (over host _)) (Ev' (positions (w.xs (runsIn (w.tab P))) (runsIn (w.tab P)))) :=
  let runs := runsIn (w.tab P)
  let xs := w.xs runs
  exec P runs xs (positions xs runs) (positions_pos xs runs) (Tabs.of (positions xs runs) w)

/-- The same over every location (`execAll`), the one the claims are stated of. -/
abbrev Witness.X (P : Prog Th Cta Clu L R host) (w : Witness Th L R) :=
  let runs := runsIn (w.tab P)
  let xs := w.xs runs
  execAll P runs xs (positions xs runs) (positions_pos xs runs) (Tabs.of (positions xs runs) w)

/-- Check the locations, every position, the meetings and the schedule, on the records of an ordinary execution
or those issued past a failed step. -/
def Witness.records (P : Prog Th Cta Clu L R host) (w : Witness Th L R) (runs : Th → List (StepOut L)) : Bool :=
  let xs := w.xs runs
  let ps := positions xs runs
  decide (mapsIn host xs) && decide ps.Nodup && decide (evOk P runs xs ps (positions_pos xs runs)) && named ps w &&
    metB (meets P runs ps) && schedB P runs (issues runs ps)

theorem Witness.records_of {w : Witness Th L R} {rs : Th → List (StepOut L)} (h : w.records P rs = true) :
    mapsIn host (w.xs rs) ∧ P.Met rs ∧ P.Scheduled rs ∧ P.Executes rs
      (execAll P rs (w.xs rs) (positions (w.xs rs) rs) (positions_pos (w.xs rs) rs) (Tabs.of (positions (w.xs rs) rs) w)) := by
  simp only [Witness.records, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hin, hnd⟩, hev⟩, -⟩, hmet⟩, hsch⟩ := h
  exact ⟨hin, met_of hmet, sched_of hsch, executes _ _ _ _ hnd hev⟩

/-- What every claim checks: each thread's steps run and their records give an execution. -/
def Witness.base (P : Prog Th Cta Clu L R host) (w : Witness Th L R) : Bool :=
  ran (w.tab P) && w.records P (runsIn (w.tab P))

theorem Witness.base_of {w : Witness Th L R} (h : w.base P = true) :
    ran (w.tab P) = true ∧ P.Runs (runsIn (w.tab P)) ∧ P.Executes (runsIn (w.tab P)) (w.X P) := by
  obtain ⟨hran, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨-, hm, hs, he⟩ := records_of hr
  exact ⟨hran, ⟨fun t => (run_runs hran t).elim fun s h => ⟨s, h.2⟩, hm, hs⟩, he⟩

theorem Witness.ext {w : Witness Th L R} (h : w.base P = true) : Exec.Ext (w.G P) (w.X P) Sum.inl Subtype.val :=
  ext_all (hm := (records_of (Bool.and_eq_true_iff.mp h).2).1) ..

/-! ## No valid step: where `step` fails before it reads its choice, or on an instruction's one choice -/

theorem stuck_of {env : Env R L} {s : TState R} (h : stuckAt env s = true) :
    ¬Exited env s ∧ ∀ r s', ¬Valid env s r s' := by
  unfold stuckAt at h
  split at h
  next g i hc =>
    refine ⟨by simp [Exited, hc], fun r s' hv => ?_⟩
    unfold Valid at hv
    rw [hc] at hv
    obtain ⟨c, hs⟩ := hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    rcases h with ((hf | hg) | ⟨hh, hr | hl⟩) | hu
    · unfold step at hs; simp [hf] at hs
    · unfold step at hs; simp [hg] at hs
    · unfold step at hs; simp [hh, Instr.step_none_of_unread env s i hr] at hs
    · unfold step at hs
      cases hf : s.fault <;> simp [hf, hh] at hs
      cases i <;> try contradiction
      all_goals
        simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        first
          | obtain ⟨_, ha, _, he, _⟩ := hs
            simp [loadChoice, Instr.step, loadStep, ha, he, Loaded] at hl; done
          | obtain ⟨_, ha, _, hb, _, hm, _, hx, _⟩ := hs
            simp only [Option.guard_eq_some'] at hx
            simp [loadChoice, Instr.step, ha, hb, hm, Loaded] at hl
            exact hl (by simpa using hx.1)
    · cases ho : onlyChoice i with
      | none => simp [ho] at hu
      | some u =>
        simp only [ho, Option.any_some, Option.isNone_iff_eq_none] at hu
        rw [u.uniq c, hu] at hs
        cases hs
  next => cases h

/-! ## Issued effects beyond a failed instruction -/

theorem past_of {env : Env R L} {s u : TState R} {c : Cross R}
    (h : pastAt env s c = some u) : Prog.Past env s u := by
  simp only [pastAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def,
    Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨g, i⟩, hc, -, ⟨⟨⟨hh, hw⟩, hd⟩, hpc⟩, rfl⟩ := h
  refine ⟨rfl, hpc.imp_right ?_, g, i, hc, fun hi he => by simp [holdsAt, hc, hi, he] at hh, fun d => ?_⟩
  · rintro ⟨⟨a, p⟩, -, ha, ⟨r, b⟩, hs, hb⟩
    exact ⟨a, r, b, ha, valid_of_stepAt hs, hb.symm⟩
  · split
    · refine hd.imp (· d ‹_›) ?_
      rintro ⟨⟨ns, p⟩, -, h⟩
      obtain ⟨⟨r, b⟩, hs⟩ := Option.isSome_iff_exists.1 h
      exact ⟨_, r, b, fun x n hx => by simp [hx], valid_of_stepAt hs⟩
    · cases hf : c.regs.find? (·.1 == d) with
      | none => simp [hf]
      | some x => exact absurd (by simpa [show x.1 = d by simpa using List.find?_some hf] using hw x (List.mem_of_find?_eq_some hf)) ‹_›

private def laterStep (env : Env R L) (s : TState R) : LaterPick R → Option (StepOut L × TState R)
  | .inl p => stepAt env s p
  | .inr c => if stuckAt env s then (pastAt env s c).map (⟨[], []⟩, ·) else none

private theorem later_of {env : Env R L} {s z : TState R} {ps : List (LaterPick R)} {rs : List (StepOut L)}
    (h : replay (laterStep env) s ps = some (rs, z)) : Prog.Later env s rs := by
  refine ⟨z, replay_of ?_ h⟩
  intro a p r b hp
  cases p with
  | inl p => exact .inl (valid_of_stepAt hp)
  | inr via =>
    simp only [laterStep, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨hs, u, hu, rfl, rfl⟩ := hp
    exact .inr ⟨stuck_of hs, rfl, past_of hu⟩

private def tailTab (P : Prog Th Cta Clu L R host) (T : RunTab Th L R) (later : Th → List (LaterPick R)) :
    RunTab Th L R :=
  Array.ofFn fun i : Fin (FinEnum.card Th) => do
    let t := (FinEnum.equiv (α := Th)).symm i
    let (_, s) ← runIn T t
    if (later t).isEmpty || stuckAt (P.env t) s then replay (laterStep (P.env t)) s (later t)
    else none

/-- Replay the ordinary runs, verify the failure and every crossing, then check the execution on all
issued records. Return the records for the launch's location check. -/
def Witness.failed (P : Prog Th Cta Clu L R host) (w : Witness Th L R) (t : Th) (later : Th → List (LaterPick R)) :
    Option (Th → List (StepOut L)) :=
  let T := w.tab P
  let U := tailTab P T later
  let rs := fun u => runsIn T u ++ runsIn U u
  let xs := w.xs rs
  let ps := positions xs rs
  let G := exec P rs xs ps (positions_pos xs rs) (Tabs.of ps w)
  if ran T && (runIn T t).any (stuckAt (P.env t) ·.2) && ran U && w.records P rs &&
      withTables G (decide G.Admitted) then some rs else none

theorem Witness.failed_of {w : Witness Th L R} {t : Th} {later : Th → List (LaterPick R)}
    {issued : Th → List (StepOut L)} (h : w.failed P t later = some issued) :
    let pre := runsIn (w.tab P)
    P.Stuck pre ∧
      (∀ u, ∃ a rs, runIn (w.tab P) u = some (pre u, a) ∧ Run (P.env u) (P.env u).start (pre u) a ∧
        issued u = pre u ++ rs ∧ (rs = [] ∨ Prog.NoStep (P.env u) a ∧ Prog.Later (P.env u) a rs)) ∧
      P.Met issued ∧ P.Scheduled issued ∧
        ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted := by
  simp only [Witness.failed, Option.ite_some_none_eq_some, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ht, hf⟩, hu⟩, hr⟩, ha⟩, rfl⟩ := h
  obtain ⟨hin, hm, hs, he⟩ := Witness.records_of hr
  obtain ⟨s, hst, run⟩ := run_runs ht t
  rw [hst] at hf
  refine ⟨⟨t, s, run, stuck_of hf⟩, ?_, hm, hs, _, _, he, (ext_all (hm := hin) ..).admitted (admitted_of _ ha)⟩
  intro u
  obtain ⟨a, entry, path⟩ := run_runs ht u
  simp only [ran, List.all_eq_true, FinEnum.mem_toList, true_implies] at hu
  obtain ⟨⟨rs, b⟩, htail⟩ := Option.isSome_iff_exists.1 (hu u)
  refine ⟨a, rs, entry, path, by simp [runsIn, htail], ?_⟩
  simp [runIn, tailTab, show ((w.tab P)[(FinEnum.equiv u).val]?).join = _ from entry] at htail
  obtain ⟨hnil | fail, path⟩ := htail
  · left; simp [hnil, replay] at path; exact path.1
  · exact .inr ⟨stuck_of fail, later_of path⟩

theorem undefined_of_failure {w : Witness Th L R} {t : Th} {later : Th → List (LaterPick R)}
    {issued : Th → List (StepOut L)} (h : w.failed P t later = some issued) : P.Undefined := by
  obtain ⟨hs,hb,he⟩ := Witness.failed_of h
  refine ⟨_,hs,issued,fun u => ?_,he⟩
  obtain ⟨a,rs,_,path⟩ := hb u
  exact ⟨a,rs,path⟩

/-! ## A hang: the execution of the events done -/

section Sub

variable {I : Ids} {E : Type} (G : Exec I E) (D : E → Prop) [DecidablePred D]

/-- The execution of the events `D` of `G` alone: `G`'s events (a reference to an event outside `D` sent to the event
itself, so `RestrictsTo` fails there), runs, layout and relations. -/
def subOf : Exec I {e // D e} where
  ev x := (G.ev x.1).mapE fun e => if h : D e then ⟨e, h⟩ else x
  ro := G.ro
  rf w l r := G.rf w.1 l r.1
  co a b := G.co a.1 b.1
  sc a b := G.sc a.1 b.1
  cta := G.cta
  clu := G.clu
  space := G.space
  home := G.home
  answer := G.answer

variable [DecidableRel G.ro] [∀ w l r, Decidable (G.rf w l r)] [DecidableRel G.co] [DecidableRel G.sc]
instance : DecidableRel (subOf G D).ro := fun a b => inferInstanceAs (Decidable (G.ro a b))
instance : ∀ w l r, Decidable ((subOf G D).rf w l r) := fun w l r => inferInstanceAs (Decidable (G.rf w.1 l r.1))
instance : DecidableRel (subOf G D).co := fun a b => inferInstanceAs (Decidable (G.co a.1 b.1))
instance : DecidableRel (subOf G D).sc := fun a b => inferInstanceAs (Decidable (G.sc a.1 b.1))

end Sub

/-- The events done, the positions `done` names. -/
abbrev doneIn (ps : List (Name Th L)) (done : List (Name Th L)) (e : Ev' ps) : Prop := ps[e] ∈ done

/-- A done event cancelled cluster `c`: a `try_cancel` issue whose response cancels it (`Prog.Hangs`' last disjunct). -/
def cancelsB {L' E : Type} {h : HostProgram Clu L'} [DecidableEq L'] [Inhabited L'] [FinEnum E] (G : Exec (ids Th Cta Clu L' h) E) (D : E → Prop)
    [DecidablePred D] (c : Clu) : Bool :=
  (FinEnum.toList E).any fun e => decide (D e) && match G.ev e with
    | .own _ _ 0 (.issue (.tryCancel r)) => decide (P.answer r = some (some c))
    | _ => false

theorem cancels_of {L' E : Type} {h : HostProgram Clu L'} [DecidableEq L'] [Inhabited L'] [FinEnum E] {G : Exec (ids Th Cta Clu L' h) E}
    {D : E → Prop} [DecidablePred D] {c : Clu} (h : cancelsB (P := P) G D c = true) :
    ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ P.answer r = some (some c) := by
  simp only [cancelsB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, -, hd, hm⟩ := h
  split at hm
  next t' q r he => exact ⟨e, t', q, r, hd, he, of_decide_eq_true hm⟩
  next => cases hm

/-- The devices hold every cluster but those of the threads `out`. -/
def heldBut (P : Prog Th Cta Clu L R host) (out : List Th) (c : Clu) : Prop := ∀ t ∈ out, P.clu (P.cta t) ≠ c
instance (P : Prog Th Cta Clu L R host) (out : List Th) : DecidablePred (heldBut P out) := fun c => by
  unfold heldBut; infer_instance

/-- **A hang**: the base; `HangAt`'s conditions on the events done (`hangParts`); the execution of the done events alone
(`subOf`) performing them and admitted. A wait lacks an enabler or fails on the values in `vals` (`WaitsAmong`).
A grant tests its allocator states together. Each thread whose events are all done exited, or a done request
cancelled its cluster. -/
def Witness.hangs (P : Prog Th Cta Clu L R host) (w : Witness Th L R) (done : List (Name Th L))
    (vals : List (Name Th L × Val)) (out : List Th := []) : Bool :=
  let runs := runsIn (w.tab P)
  let ps := positions (w.xs runs) runs
  let G := w.G P
  let D := doneIn ps done
  let R := heldBut P out
  let H := subOf G D
  let vc : Ev' ps → List Val := fun b => (vals.filter (·.1 = ps[b])).map (·.2)
  w.base P && decide (hangParts G D R).1 && decide (∀ x, (H.ev x).mapE Subtype.val = G.ev x.1) && (verdict H).1 &&
    decide (∀ b, G.WaitsAt D b → R (G.cluOf b) → blockedAmong G D H vc (FinEnum.toList _) b) &&
    (FinEnum.toList Th).all fun t => !decide (∀ e, G.thOf e = some t → D e) ||
      ((runIn (w.tab P) t).map fun (_, s) => ((P.env t).code[s.pc]?).isNone).getD false ||
      cancelsB (P := P) G D (P.clu (P.cta t))

theorem hangs_held {w : Witness Th L R} {done : List (Name Th L)} {vals : List (Name Th L × Val)}
    {out : List Th} (h : w.hangs P done vals out = true) : P.Hangs := by
  simp only [Witness.hangs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb, hD⟩, hP⟩, hA⟩, hW⟩, hX⟩ := h
  obtain ⟨hran, hruns, hex⟩ := Witness.base_of hb
  have hG : (w.G P).HangAt (doneIn _ done) (heldBut P out) := by
    have h1 : (hangParts (w.G P) (doneIn _ done) (heldBut P out)).1 := of_decide' hD
    have hperf : (w.G P).RestrictsTo (doneIn _ done) (subOf (w.G P) (doneIn _ done)) :=
      (performs_iff _ _ _ rfl rfl rfl rfl rfl rfl).2 (of_decide' hP)
    have h2 := waits_of (w.G P) (doneIn _ done) (heldBut P out) (subOf (w.G P) (doneIn _ done)) _
      ⟨hperf, admitted_of _ hA, FinEnum.toList _, of_decide' hW⟩
    exact hang_of _ _ _ _ h1 h2
  refine ⟨_, hruns.2, _, w.X P, Sum.elim (doneIn _ done) fun _ => True, _, hex,
    (Witness.ext hb).hangAt (fun _ => Iff.rfl) (fun x hx => ?_) hG, fun t => ?_⟩
  · rcases x with e | _
    · exact absurd rfl (hx e)
    · trivial
  · obtain ⟨s, hr, hRun⟩ := run_runs hran t
    refine ⟨s, hRun, fun hall => ?_⟩
    simp only [List.all_eq_true, FinEnum.mem_toList, true_implies, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hX
    rcases hX t with (hn | hx) | hc
    · exact absurd (fun e he => hall (.inl e) (((Witness.ext hb).thOf_g e).trans he)) hn
    · rw [hr] at hx
      exact .inl (by simpa [Exited] using hx)
    · obtain ⟨e, t', q, r, hd, he, ha⟩ := cancels_of hc
      exact .inr ⟨.inl e, t', q, r, hd, ((Witness.ext hb).ev e).trans (by rw [he]; rfl), ha⟩

/-- `hangs_held` with every cluster held, as of one launch. -/
theorem hangs_of {w : Witness Th L R} {done : List (Name Th L)} {vals : List (Name Th L × Val)}
    (h : w.hangs P done vals = true) : P.Hangs := hangs_held h

/-! ## The claims -/

/-- What a bad verdict claims of a witness (`Prog.Safe`'s ways to fail): something wrong in runs stopped anywhere, a
fault at the end of complete runs, thread `t` left where no step is valid, a hang at the events `done` (each waiting
event's condition tried on `vals`' values), the clusters of the threads `out` not held. -/
inductive Claim (Th L : Type)
  | wrong
  | faulty
  | stuck (t : Th)
  | hang (done : List (Name Th L)) (vals : List (Name Th L × Val)) (out : List Th)

/-- What the check decides of a witness once, for all its claims: its base, its execution's verdict (`verdict`, the
racing pairs by position) and whether its runs are complete. -/
structure Judged (Th L : Type) where
  base : Bool
  verdict : Bool × Bool × Bool × List String × List (Name Th L × Name Th L)
  complete : Bool

def Witness.judge (P : Prog Th Cta Clu L R host) (w : Witness Th L R) : Judged Th L :=
  let runs := runsIn (w.tab P)
  let ps := positions (w.xs runs) runs
  let v := verdict (w.G P)
  { base := w.base P,
    verdict := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.map fun (a, b) => (ps[a], ps[b])),
    complete := completeB P (w.tab P) (issues runs ps) }

/-- The check of a bad claim, on the witness's judgment `j` (`Witness.bad`: `w.judge P`'s). -/
def Judged.bad (j : Judged Th L) (P : Prog Th Cta Clu L R host) (w : Witness Th L R) : Claim Th L → Bool
  | .wrong => j.base && j.verdict.1 && j.verdict.2.1
  | .faulty => j.base && j.verdict.1 && j.verdict.2.2.1 && j.complete
  | .stuck t => j.base && j.verdict.1 && ((runIn (w.tab P) t).map fun (_, s) => stuckAt (P.env t) s).getD false
  | .hang done vals out => w.hangs P done vals out

def Witness.bad (P : Prog Th Cta Clu L R host) (w : Witness Th L R) (c : Claim Th L) : Bool := (w.judge P).bad P w c

/-- **A bad claim checked: the program is not safe.** -/
theorem not_safe (w : Witness Th L R) (c : Claim Th L) (h : w.bad P c = true) : ¬P.Safe := by
  rintro ⟨hu, ⟨n, hn⟩, hh⟩
  cases c with
  | wrong =>
    simp only [Witness.bad, Judged.bad, Witness.judge, Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, hw⟩ := h
    obtain ⟨-, hruns, hex⟩ := Witness.base_of hb
    exact (hn _ hruns _ _ hex ((Witness.ext hb).admitted (admitted_of _ ha))).2.1 ((Witness.ext hb).wrong (wrong_of _ hw))
  | faulty =>
    simp only [Witness.bad, Judged.bad, Witness.judge, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hb, ha⟩, hf⟩, hc⟩ := h
    obtain ⟨hran, hruns, hex⟩ := Witness.base_of hb
    exact (hn _ hruns _ _ hex ((Witness.ext hb).admitted (admitted_of _ ha))).2.2 (complete_of hran hc)
      ((Witness.ext hb).faulty (faulty_of _ hf))
  | stuck t =>
    simp only [Witness.bad, Judged.bad, Witness.judge, Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, hs⟩ := h
    obtain ⟨hran, hruns, hex⟩ := Witness.base_of hb
    obtain ⟨s, hr, hRun⟩ := run_runs hran t
    rw [hr] at hs
    obtain ⟨hne, hno⟩ := stuck_of (by simpa using hs)
    exact hu ⟨_, ⟨t, s, hRun, hne, hno⟩, _, fun u => (hruns.1 u).elim fun z run =>
      ⟨z, [], run, (List.append_nil _).symm, .inl rfl⟩, hruns.2.1, hruns.2.2, _, w.X P, hex,
      (Witness.ext hb).admitted (admitted_of _ ha)⟩
  | hang done vals out => exact hh (hangs_held h)

/-- The check of an outcome on the witness's judgment `j` (`Witness.outcome`: `w.judge P`'s): the base, complete runs,
admitted, each answer the event at its position, each final cell's bytes listed and its value. -/
def Judged.outcome (j : Judged Th L) (P : Prog Th Cta Clu L R host) (w : Witness Th L R)
    (answers : List ((Th × Nat × Nat × Nat) × Ev L)) (bytes : List (List L × Nat)) : Bool :=
  let xs := w.xs (runsIn (w.tab P))
  j.base && j.complete && j.verdict.1 &&
    answers.all (fun ((t, i, k, j), e) => decide (ownAt (runsIn (w.tab P)) t i k j = some e)) &&
    bytes.all fun (ls, v) => ls.all (· ∈ xs.locs) && finalHolds (w.G P) (ls.map (toLocs xs)) (.num v)

def Witness.outcome (P : Prog Th Cta Clu L R host) (w : Witness Th L R) (answers : List ((Th × Nat × Nat × Nat) × Ev L))
    (bytes : List (List L × Nat)) : Bool :=
  (w.judge P).outcome P w answers bytes

theorem map_toLocs {xs : Listed L} {ls : List L} (h : ∀ l ∈ ls, l ∈ xs.locs) : (ls.map (toLocs xs)).map Subtype.val = ls := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ls]
  exact List.map_congr_left fun l hl => by simp [toLocs, h l hl]

/-- **An outcome checked: admitted.** Runs of the program, complete, with an admitted execution of them, each answer
the event at its position, each final cell's bytes returning its value from their coherence-last writes. -/
theorem admits (w : Witness Th L R) (answers : List ((Th × Nat × Nat × Nat) × Ev L)) (bytes : List (List L × Nat))
    (h : w.outcome P answers bytes = true) :
    ∃ runs, P.Runs runs ∧ P.Complete runs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G ∧
      G.Admitted ∧ (∀ x ∈ answers, ownAt runs x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 = some x.2) ∧
      ∀ x ∈ bytes, G.Returns (fun w l => l ∈ x.1 ∧ G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l →
        ¬G.co w w') x.1 (.num x.2) := by
  simp only [Witness.outcome, Judged.outcome, Witness.judge, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hc⟩, ha⟩, hans⟩, hbytes⟩ := h
  obtain ⟨hran, hruns, hex⟩ := Witness.base_of hb
  refine ⟨_, hruns, complete_of hran hc, _, w.X P, hex, (Witness.ext hb).admitted (admitted_of _ ha),
    fun x hx => of_decide_eq_true (hans x hx), fun x hx => ?_⟩
  obtain ⟨hin, hfin⟩ := hbytes x hx
  have hl := map_toLocs fun l hl => of_decide_eq_true (hin l hl)
  have := ((Witness.ext hb).returns_last _ _).2 (of_decide' hfin)
  rwa [hl] at this

end Cert

/-! ## A found run's program and witness (`Found.Run`) -/

/-- A found run's threads and locations: the launch's threads; the locations its program keeps (`Found.Run.keep`), by
their index there, and one more for every other location. -/
abbrev RTh (x : Found.Run Front.Reg) : Type := Fin x.La.envs.length
abbrev RLoc (x : Found.Run Front.Reg) : Type := Fin (x.keep.length + 1)

/-- A location numbered by the launch, as the run's program numbers it. -/
def Found.Run.loc (x : Found.Run Front.Reg) (n : Nat) : RLoc x := ⟨min (x.keep.idxOf n) x.keep.length, by omega⟩

/-- A location of the run's program as the launch numbers it (`Found.Run.loc`'s inverse on the locations it keeps). -/
def Found.Run.back (x : Found.Run Front.Reg) (l : RLoc x) : Nat := x.keep.getD l.val 0

/-- The model's program a found run is a run of: the launch's threads, each with its decoded code whole (an absent
cluster's threads run nothing in the run, `Prog.Complete` cancelling them), CTAs and clusters, over the locations the
run's program keeps, each with the launch's initial value, space (`Launch.space`) and home (the extra one: any; a run
touching it is refused, `merges`), and the launch's responses. -/
def Found.Run.progOn (x : Found.Run Front.Reg) (host : HostProgram Nat (RLoc x)) (d : Front.Decoded) : Prog (RTh x) Nat Nat (RLoc x) Front.Reg host :=
  { env := fun t => Env.map x.loc (x.La.envs[t].pair.map fun p =>
      -- a peer named back through the locations kept; the extra one (cells the search trims) its own peer
      ⟨fun l => if l.val = x.keep.length then some l else (p.peer (x.back l)).map x.loc, x.loc p.hand⟩)
      { x.La.envs[t] with code := ((d.threads[t.val]?).map (·.env.code)).getD [] }
    cta := fun t => x.La.ctas.getD t.val 0
    clu := x.La.clu
    init := fun l => ((x.keep[l.val]?).map x.La.init).getD (.num 0)
    space := fun l => ((x.keep[l.val]?).map x.La.space).getD .global
    home := fun l => ((x.keep[l.val]?).map x.La.home).getD 0
    answer := x.La.answer }

/-- The program of a found run of one launch. -/
def Found.Run.prog (d : Front.Decoded) (x : Found.Run Front.Reg) : Prog (RTh x) Nat Nat (RLoc x) Front.Reg := x.progOn {} d

/-- What the host fixes of a found run's launches, over the locations its program keeps. -/
def Found.Run.host (x : Found.Run Front.Reg) : HostProgram Nat (RLoc x) := if x.La.several then
  { x.La.host with mapped := x.La.host.mapped.map fun f l =>
      if l.val = x.keep.length then (l, 0) else (x.loc (f (x.back l)).1, (f (x.back l)).2) } else {}

/-- A position as the check names it; a thread past the launch's, the extra location's initial value (no run has it). -/
def Found.Run.name (x : Found.Run Front.Reg) : Name Nat Nat → Name (RTh x) (RLoc x)
  | .init l => .init ⟨min l x.keep.length, by omega⟩
  | .own t i k j => if h : t < x.La.envs.length then .own ⟨t, h⟩ i k j else .init ⟨x.keep.length, by omega⟩
  | .unit t i u j => if h : t < x.La.envs.length then .unit ⟨t, h⟩ i u j else .init ⟨x.keep.length, by omega⟩

/-- The witness of a found run (`Cert.Witness`). -/
def Found.Run.witness (x : Found.Run Front.Reg) : Cert.Witness (RTh x) (RLoc x) Front.Reg :=
  { steps := fun t => x.steps.getD t.val []
    rf := x.rf.map fun (w, l, r) => (x.name w, ⟨min l x.keep.length, by omega⟩, x.name r)
    co := x.co.map fun (a, b) => (x.name a, x.name b)
    sc := x.sc.map fun (a, b) => (x.name a, x.name b)
    -- where the host maps a memory twice, an event's bytes may be other locations than its run names
    locs := (x.finals.flatMap fun (ls, _) => ls.map x.loc) ++ if x.La.several then x.keep.map x.loc else [] }

end Lachesis
