import Proofs.Exist.Theorem
import Proofs.Kit.Flat
import Proofs.Kit.Warp.LaneStep

/-!
# Several launches: a safe program has a complete run

Launches with nothing between them run at once and may wait for one another, so no order of whole launches is a run. The
serial construction of one launch (`Theorem.lean`) is used in stages instead. A stage is the set `A` of threads whose
prerequisites have all exited; the others are held before their first event (`gate`). A cut of the stage grows until its threads have
exited or can only stop together. Where more prerequisites have exited by then, the next stage goes on from the same cut
(`regate`). Otherwise either every thread has exited, or the program hangs: the devices hold the stage's launches, and
each other one is held back at its first event. A launch that may start while a prerequisite is in flight is started
after it all the same: that run is one too, and a hang may hold the launch back as well (`Exec.KeptBack`). A held thread is given the register
computations before that event, as it is only by its events that an execution knows a thread.

Every cut runs a launch after its prerequisites (`Staged`), so its rank rises along the starts of launches too, and it
is an admitted execution of the program itself (`Staged.sound`). It is built on the bytes the program's locations name
(`Prog.flat`), a program of one launch by type.
-/

namespace Lachesis.Exist

open Exec List Lachesis.Real
open Realizable (Answers byRank closed run_valid)
open Front (Reg)

variable {Th Cta Clu L : Type} {host : HostProgram Clu L} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]

/-! ## The threads a stage runs -/

section Gate

variable {Q : Prog Th Cta Clu L Reg} {A B : Set Th} {t : Th} {s z : TState Reg}

/-- The register computations a code begins with, which record no event. -/
def quietLines (code : List (Guard Reg × Instr Reg)) : Nat :=
  (code.takeWhile fun x => x.1.isNone && x.2 matches .alu ..).length

theorem quietLines_alu {code : List (Guard Reg × Instr Reg)} {j : Nat} (h : j < quietLines code) :
    ∃ o d xs, code[j]? = some (none,.alu o d xs) := by
  have pre := List.takeWhile_prefix (l := code) fun x => x.1.isNone && x.2 matches .alu ..
  have at_ := List.prefix_iff_getElem?.mp pre j h
  have ok := List.all_eq_true.mp (List.all_takeWhile (l := code) (p := fun x => x.1.isNone && x.2 matches .alu ..)) _ (List.getElem_mem h)
  generalize (code.takeWhile fun x => x.1.isNone && x.2 matches .alu ..)[j] = x at at_ ok
  obtain ⟨_|_,i⟩ := x <;> simp at ok
  cases i <;> simp at ok
  exact ⟨_,_,_,at_⟩

theorem quietLines_le (code : List (Guard Reg × Instr Reg)) : quietLines code ≤ code.length :=
  (List.takeWhile_prefix _).length_le

/-- Where a held thread stops. -/
def Env.firstEvent (e : Env Reg L) : Nat := max e.entry (quietLines e.code)

open Classical in
/-- The program with only the threads of `A` given their code, each other held before its first event. -/
noncomputable def gate (Q : Prog Th Cta Clu L Reg) (A : Set Th) : Prog Th Cta Clu L Reg :=
  { Q with env := fun t => { Q.env t with code := if t ∈ A then (Q.env t).code else (Q.env t).code.take (quietLines (Q.env t).code) } }

theorem gate_env (h : t ∈ A) : (gate Q A).env t = Q.env t := by simp [gate,h]

theorem gate_line {j : Nat} {x : Guard Reg × Instr Reg} (h : ((gate Q A).env t).code[j]? = some x) :
    (Q.env t).code[j]? = some x ∧ (t ∈ A ∨ j < quietLines (Q.env t).code ∧ ∃ o d xs, x = (none,.alu o d xs)) := by
  by_cases ht : t ∈ A
  · exact ⟨by rwa [gate_env ht] at h,.inl ht⟩
  · have h : ((Q.env t).code.take (quietLines (Q.env t).code))[j]? = some x := by simpa [gate,ht] using h
    have lt : j < quietLines (Q.env t).code := by
      have := (List.getElem?_eq_some_iff.mp h).1
      rw [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt lt] at h
    obtain ⟨o,d,xs,e⟩ := quietLines_alu lt
    exact ⟨h,.inr ⟨lt,o,d,xs,Option.some.inj (h.symm.trans e)⟩⟩

theorem gate_mem {x : Guard Reg × Instr Reg} (h : x ∈ ((gate Q A).env t).code) :
    x ∈ (Q.env t).code ∧ (t ∈ A ∨ ∃ o d xs, x = (none,.alu o d xs)) := by
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨h1,h2⟩ := gate_line h
  exact ⟨List.mem_of_getElem? h1,h2.imp_right fun h => h.2⟩

/-- At a line of the stage a thread has the steps it has in the program. -/
theorem gate_valid_iff {r x} (h : ((gate Q A).env t).code[s.pc]? = some x) :
    Valid ((gate Q A).env t) s r z ↔ Valid (Q.env t) s r z := by
  by_cases ht : t ∈ A
  · rw [gate_env ht]
  · obtain ⟨h1,h2⟩ := gate_line h
    obtain ⟨_,o,d,xs,rfl⟩ := h2.resolve_left ht
    unfold Valid
    rw [h,h1]
    exact Iff.rfl

theorem gate_valid {r} (h : Valid ((gate Q A).env t) s r z) :
    Valid (Q.env t) s r z ∧ (t ∈ A ∨ r = ⟨[],[]⟩ ∧ z.pc = s.pc + 1 ∧ s.pc < quietLines (Q.env t).code) := by
  cases line : ((gate Q A).env t).code[s.pc]? with
  | none => exact (Exited.no_valid line _ _ h).elim
  | some x =>
    have hv := (gate_valid_iff line).mp h
    refine ⟨hv,?_⟩
    obtain ⟨h1,h2⟩ := gate_line line
    refine h2.imp_right ?_
    rintro ⟨lt,o,d,xs,rfl⟩
    unfold Valid at hv
    rw [h1] at hv
    obtain ⟨told,pick,hv⟩ := hv
    simp only [step,Guard.eval,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      exists_eq_left',ite_true,Prod.mk.injEq] at hv
    obtain ⟨_,_,_,_,rfl,rfl⟩ := hv
    exact ⟨rfl,rfl,lt⟩

theorem gate_run {rs} (h : Run ((gate Q A).env t) s rs z) :
    Run (Q.env t) s rs z ∧ (t ∉ A → (∀ r ∈ rs, r = ⟨[],[]⟩) ∧ s.pc ≤ z.pc ∧ (z.pc = s.pc ∨ z.pc ≤ quietLines (Q.env t).code)) := by
  induction rs generalizing s with
  | nil => cases h; exact ⟨rfl,fun _ => ⟨by simp,le_rfl,.inl rfl⟩⟩
  | cons r rs ih =>
    obtain ⟨u,hv,h⟩ := h
    obtain ⟨h1,h2⟩ := gate_valid hv
    obtain ⟨h3,h4⟩ := ih h
    refine ⟨⟨u,h1,h3⟩,fun ht => ?_⟩
    obtain ⟨rfl,pc,lt⟩ := h2.resolve_left ht
    obtain ⟨all,le,h5⟩ := h4 ht
    refine ⟨fun q hq => ?_,by omega,.inr (by omega)⟩
    rcases List.mem_cons.mp hq with rfl|hq
    exacts [rfl,all q hq]

/-- A held thread that can go no further is at its first event. -/
theorem gate_end {rs} (ht : t ∉ A) (h : Run ((gate Q A).env t) ((gate Q A).env t).start rs z)
    (ex : Exited ((gate Q A).env t) z) : z.pc = Env.firstEvent (Q.env t) := by
  have ge : quietLines (Q.env t).code ≤ z.pc := by
    have h : ((Q.env t).code.take (quietLines (Q.env t).code))[z.pc]? = none := by simpa [Exited,gate,ht] using ex
    have := List.getElem?_eq_none_iff.mp h
    rwa [List.length_take,Nat.min_eq_left (quietLines_le _)] at this
  obtain ⟨_,le,h⟩ := (gate_run h).2 ht
  change (Q.env t).entry ≤ _ at le
  change z.pc = (Q.env t).entry ∨ _ at h
  unfold Env.firstEvent
  omega

/-- A held thread has done nothing. -/
theorem gate_quiet {p : Prefix (gate Q A)} (e : Node p.rs) (h : thd e.1 = some t) : t ∈ A := by
  by_contra hu
  have none := ((gate_run (p.run t)).2 hu).1
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => cases h
  | own _ i k j =>
    cases h
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [none r (List.mem_of_getElem? hr)] at hx
    cases hx
  | unit _ i k j =>
    cases h
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [none r (List.mem_of_getElem? hr)] at hx
    cases hx

/-- A stage of whole CTAs is fit where the program is. -/
theorem Basis.gate (fit : Basis Q) (whole : ∀ t u, Q.cta t = Q.cta u → t ∈ A → u ∈ A) : Basis (gate Q A) where
  launch := fit.launch
  multi := fit.multi
  reduces t h g k m a sem o d hm := fit.reduces t h g k m a sem o d (gate_mem hm).1
  fails := fit.fails.imp_right fun h t _ _ _ _ hm => h t _ _ _ _ (gate_mem hm).1
  places := fit.places
  meets := fit.meets
  fresh := fit.fresh
  shared t u h := by
    obtain ⟨h1,h2,h3,h4⟩ := fit.shared t u h
    refine ⟨?_,h2,h3,h4⟩
    by_cases ht : t ∈ A
    · rw [gate_env ht,gate_env (whole _ _ h.1 ht),h1]
    · have hu : u ∉ A := fun hu => ht (whole _ _ h.1.symm hu)
      simp [Exist.gate,ht,hu,h1]
  barriers := fit.barriers
  counts t u j g b x f h line s z rs us h1 h2 h3 h4 h5 := by
    obtain ⟨line,ht⟩ := gate_line line
    replace ht := ht.resolve_right (by simp)
    have hu := whole _ _ h.1 ht
    rw [gate_env ht,gate_env hu]
    rw [gate_env ht] at h4
    rw [gate_env hu] at h5
    exact fit.counts t u j g b x f h line s z rs us h1 h2 h3 h4 h5
  words := fit.words
  locate := fit.locate
  widths t s r z h := fit.widths t s r z (gate_valid h).1
  nodup t s r z h := fit.nodup t s r z (gate_valid h).1
  polls t g i h := by
    obtain ⟨h,ht | ⟨_,_,_,eq⟩⟩ := gate_mem h
    · rw [gate_env ht]
      exact fit.polls t g i h
    · cases eq; trivial
  syncs t g b n f h := fit.syncs t g b n f (gate_mem h).1
  aligned t g sem w k d a xs body p pos h := fit.aligned t g sem w k d a xs body p pos (gate_mem h).1
  allocators := fit.allocators
  cells t a n g h := fit.cells t a n g (gate_mem h).1
  pairs := fit.pairs

theorem gate_placed (h : PlacedAt (Q.env t) s) : PlacedAt ((gate Q A).env t) s :=
  ⟨fun g a b line => h.1 g a b (gate_line line).1,fun r z hv => h.2 r z (gate_valid hv).1⟩

/-- A cut of a stage, in a later one. -/
def regate (a : Cut (gate Q A)) (le : A ⊆ B) (fit : Basis (gate Q B)) (next : ∀ t, PlacedAt ((gate Q B).env t) (a.s t)) :
    Cut (gate Q B) where
  fit := fit
  rs := a.rs
  s := a.s
  run t := by
    by_cases ht : t ∈ B
    · rw [gate_env ht]; exact (gate_run (a.run t)).1
    · have hA : t ∉ A := fun h => ht (le h)
      have same : (gate Q B).env t = (gate Q A).env t := by simp [gate,ht,hA]
      rw [same]; exact a.run t
  met := a.met
  failed := a.failed
  called := a.called
  key := a.key
  mono := a.mono
  placed := a.placed
  ok := a.ok
  intact := a.intact
  next := next
  clocks := a.clocks
  fresh := a.fresh
  memory := a.memory
  snapshot := a.snapshot
  credit := a.credit

end Gate

/-! ## One thread after another -/

section After

variable {Q : Prog Th Cta Clu L Reg} {t u : Th}

/-- Thread `t` has exited, no line of it having failed, and all it did comes before all that `u` has done. -/
def After (p : Prefix Q) (t u : Th) : Prop :=
  Exited (Q.env t) (p.s t) ∧ (∀ r ∈ p.rs t, r.fails = false) ∧ ∀ n m, Good p.rs n → Good p.rs m → thd n = some t → thd m = some u →
    keyOf p.key n < keyOf p.key m

/-- What is so at a cut is so after any wave from it: an exited thread is in none, and a wave comes after the cut. -/
theorem After.wave {a : Cut Q} (h : After a.toPrefix t u) (w : Wave a) : After w.extended t u := by
  obtain ⟨ex,fine,lt⟩ := h
  have out : t ∉ w.group := fun ht => Exited.no_valid ex _ _ (w.on t ht).valid
  have same : w.rs t = a.rs t := ite_eq_right out
  refine ⟨?_,by change ∀ r ∈ w.rs t, _; rwa [same],fun n m hn hm tn tm => ?_⟩
  · change Exited _ (w.state t)
    rw [Wave.state,ite_eq_right out]
    exact ex
  have old : Good a.rs n := by
    cases n with
    | init => trivial
    | own _ i k j =>
      cases tn
      change (ownAt w.rs t i k j).isSome at hn
      simpa only [Good,ownAt,same] using hn
    | unit _ i k j =>
      cases tn
      change (unitAt w.rs t i k j).isSome at hn
      simpa only [Good,unitAt,same] using hn
  change keyOf w.key n < keyOf w.key m
  rw [(w.retain old).2.1]
  have late (i k j) (hi : ¬i < (a.rs u).length) : a.nextKey ≤ w.key u i k j := by
    unfold Wave.key
    rw [ite_eq_right hi]
    exact Nat.le_add_right _ _
  cases m with
  | init => cases tm
  | own v i k j =>
    cases tm
    by_cases hi : i < (a.rs u).length
    · have good : Good a.rs (.own u i k j) := by
        change (ownAt w.rs u i k j).isSome at hm
        rwa [w.prior_own hi] at hm
      rw [(w.retain good).2.1]
      exact lt _ _ old good tn rfl
    · exact (a.key_lt old).trans_le (late i k j hi)
  | unit v i k j =>
    cases tm
    by_cases hi : i < (a.rs u).length
    · have good : Good a.rs (.unit u i k j) := by
        change (unitAt w.rs u i k j).isSome at hm
        rwa [w.prior_unit hi] at hm
      rw [(w.retain good).2.1]
      exact lt _ _ old good tn rfl
    · exact (a.key_lt old).trans_le (late i 0 k hi)

/-- Its events are ranked so. -/
theorem After.rank {p : Prefix Q} (h : After p t u) {a b : Node p.rs} (ha : thd a.1 = some t) (hb : thd b.1 = some u) :
    p.rank a < p.rank b := by
  refine keyRank_key a.2 b.2 (fun l e => ?_) (h.2.2 _ _ a.2 b.2 ha hb)
  rw [e] at hb
  cases hb

/-- An event's thread is its name's. -/
theorem thd_of (p : Prefix Q) (e : Node p.rs) : p.full.thOf e = thd e.1 := by
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => rfl
  | own t i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    rw [Exec.thOf,show p.full.ev ⟨_,hg⟩ = _ from Real.ev_own hg hx]
    rfl
  | unit t i u j =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hg
    have he := Real.ev_unit (P := Q) (ρ := p.rank) hg hb
    obtain ⟨_,_,_,_,_,_,eq,_,hi,_⟩ := Real.unit_node (fun t => closed (p.run t)) he
    cases congrArg Subtype.val eq
    generalize pick p.rs (fun e => e) ⟨.unit t i u j,hg⟩ (.own t i 0 u) = z at he hi
    obtain ⟨_,hz⟩ := z
    cases hi
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hz
    rw [Exec.thOf,show p.full.ev ⟨_,hg⟩ = _ from he]
    dsimp only
    rw [show p.full.ev ⟨_,hz⟩ = _ from Real.ev_own hz hx]
    rfl

end After

/-! ## The program's launches -/

/-- Thread `t`'s launch is a prerequisite of thread `u`'s, one that ends before it starts or one that may be in flight. -/
def Prereq (P : Prog Th Cta Clu L Reg host) (t u : Th) : Prop :=
  host.launch (P.clu (P.cta t)) ∈ host.prereqs (host.launch (P.clu (P.cta u))) ∨
    host.launch (P.clu (P.cta t)) ∈ host.inFlight (host.launch (P.clu (P.cta u)))

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Clu] [Inhabited L] [Fintype Th] in
theorem prereq_of {P : Prog Th Cta Clu L Reg host} {E : Type} {G : Exec (ids Th Cta Clu L host) E} (cta : G.cta = P.cta)
    (clu : G.clu = P.clu) {t u : Th} : G.Prereq t u ∨ G.InFlight t u ↔ Prereq P t u := by
  simp only [Exec.Prereq,Exec.InFlight,Exec.launchOf,cta,clu]; rfl

/-- What the existence of a run asks of a program of several launches, beside a fit program of its bytes (`Prog.flat`).
Of one launch it asks no more than `Fit`. -/
structure Hosted (P : Prog Th Cta Clu L Reg host) : Prop where
  fit : Basis P.flat
  /-- A pair's places are renamed with the bytes, and no two warp instances name one byte. -/
  peers : P.PeersFlat
  meets : ∀ t u μ ν n m, host.byte ((P.env t).meet μ n) = host.byte ((P.env u).meet ν m) → (P.env t).meet μ n = (P.env u).meet ν m
  /-- A prerequisite is an earlier launch. -/
  order : ∀ t u, Prereq P t u → host.launch (P.clu (P.cta t)) < host.launch (P.clu (P.cta u))
  /-- A thread of a launch with prerequisites begins at its launch's start (`Front.startAfter`). -/
  first : ∀ t u, Prereq P t u → (P.env u).code[Env.firstEvent (P.env u)]? = some (none, .asyncWait .start)
  /-- A prerequisite's thread no line of which failed ends only by an `exit`, never past its last line. -/
  ends : ∀ t u, Prereq P t u → ∀ rs s, Run (P.env t) (P.env t).start rs s → (∀ r ∈ rs, r.fails = false) → Exited (P.env t) s →
    ∃ r ∈ rs, Ev.exit ∈ r.own.flatten
  maps : PlacedMaps P

section Stage

variable {P : Prog Th Cta Clu L Reg host} {A : Set Th}

/-- Each launch that runs in the stage comes after its prerequisites. -/
def Staged (P : Prog Th Cta Clu L Reg host) (A : Set Th) (p : Prefix (gate P.flat A)) : Prop :=
  ∀ t u, Prereq P t u → u ∈ A → t ∈ A ∧ After p t u

theorem Staged.wave {a : Cut (gate P.flat A)} (h : Staged P A a.toPrefix) (w : Wave a) : Staged P A w.extended :=
  fun t u hp hu => ⟨(h t u hp hu).1,(h t u hp hu).2.wave w⟩

theorem staged_keep : Invariant (Staged P A) where
  single a h t _ _ line off _ _ hv := by
    obtain ⟨w,ne,whole⟩ := ordinary a.fit a line off hv
    exact ⟨w,ne,whole,h.wave w⟩
  group _ h _ w := h.wave w

theorem met_raw (H : Hosted P) {rs : Th → List (StepOut L)} (run : ∀ t, ∃ s, Run (P.env t) (P.env t).start (rs t) s)
    (met : P.flat.Met (flatten host rs)) : P.Met rs := by
  have word {t i k j l o y} (h : ownAt rs t i k j = some (.meet l o y)) : ∃ μ n, l = (P.env t).meet μ n := by
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,hv⟩ := run_valid (run t).choose_spec (List.mem_of_getElem? hr)
    obtain ⟨_,_,_,facts⟩ := _root_.Lachesis.Warp.stepFacts hv
    exact ⟨_,_,(facts.meet l o y ⟨k,j,h⟩).2.2.1⟩
  intro t i k j l x ins h q o
  rw [met t i k j (host.byte l) x ins (by rw [ownAt_flat,h]; rfl) q o]
  constructor
  · rintro ⟨u,i',k',j',y,h',hl⟩
    rw [ownAt_flat] at h'
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp h'
    cases z with
    | meet l' o' y' =>
      simp only [Ev.map,Ev.meet.injEq] at eq
      obtain ⟨eq,rfl,rfl⟩ := eq
      obtain ⟨μ,n,rfl⟩ := word h
      obtain ⟨ν,m,rfl⟩ := word hz
      rw [H.meets _ _ _ _ _ _ eq] at hz
      exact ⟨u,i',k',j',_,hz,hl⟩
    | _ => cases eq
  · rintro ⟨u,i',k',j',y,h',hl⟩
    exact ⟨u,i',k',j',y,by rw [ownAt_flat,h']; rfl,hl⟩

/-- The program's own runs of a prefix. -/
theorem raw (H : Hosted P) (p : Prefix (gate P.flat A)) : ∃ rs : Th → List (StepOut L), p.rs = flatten host rs ∧
    (∀ t, Run (P.env t) (P.env t).start (rs t) (p.s t)) ∧ P.Runs rs := by
  have own (t) := (H.peers.run (t := t) (s := (P.env t).start)).mp (gate_run (p.run t)).1
  choose rs run eq using own
  have eq : p.rs = flatten host rs := funext eq
  refine ⟨rs,eq,run,fun t => ⟨_,run t⟩,met_raw H (fun t => ⟨_,run t⟩) (eq ▸ p.met),fun t i j r h => ?_,?_,?_⟩
  all_goals have failed (t i j r) (h : ownAt rs t i 0 j = some (.issue (.tryCancel r))) : P.answer r = some none :=
    p.failed t i j r (by rw [eq,ownAt_flat,h]; rfl)
  · rw [failed _ _ _ _ h]; rfl
  · rintro t i c ⟨r,j,h,hc⟩
    rw [failed _ _ _ _ h] at hc; cases hc
  · rintro t i c ⟨r,j,h,hc⟩
    rw [failed _ _ _ _ h] at hc; cases hc

/-- A thread's event at a position of its runs. -/
theorem event_at {rs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L host) E} (hx : P.Executes rs G)
    {t : Th} {i k j : Nat} {x : Ev L} (h : ownAt rs t i k j = some x) : ∃ e, G.ev e = .own t (t,i) k x := by
  obtain ⟨name,_,cov,hev,_⟩ := hx
  obtain ⟨e,he⟩ := cov (.own t i k j) (by simp [Prog.evAt,h])
  have hv := hev e
  rw [he,Prog.evAt,h] at hv
  refine ⟨e,?_⟩
  cases hg : G.ev e <;> rw [hg] at hv <;> cases hv
  rfl

/-- A thread that ended by an exit recorded it. -/
theorem Hosted.exit_event (H : Hosted P) {rs : Th → List (StepOut L)} {t u : Th} {s : TState Reg} (hp : Prereq P t u)
    (run : Run (P.env t) (P.env t).start (rs t) s) (fine : ∀ r ∈ rs t, r.fails = false) (ex : Exited (P.env t) s) :
    ∃ i k j, ownAt rs t i k j = some .exit := by
  obtain ⟨r,hr,hx⟩ := H.ends t u hp _ _ run fine ex
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨row,hk,hj⟩ := List.mem_flatten.mp hx
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hk
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hj
  exact ⟨i,k,j,by simp [ownAt,hi,hk,hj]⟩

theorem open_exited {t : Th} {s : TState Reg} (ht : t ∈ A) :
    Exited ((gate P.flat A).env t) s ↔ Exited (P.env t) s := by rw [gate_env ht]; rfl

/-- What a grid wait of thread `u` waits for, in names. -/
theorem after_grid {E : Type} {G : Exec (ids Th Cta Clu L host) E} (cta : G.cta = P.cta) (clu : G.clu = P.clu) {a w : E}
    (h : G.AfterGrid a w) : ∃ t u, G.thOf a = some t ∧ G.thOf w = some u ∧ Prereq P t u := by
  obtain ⟨t,ha,u,hw,hp⟩ := h
  exact ⟨t,u,ha,hw,(prereq_of cta clu).mp (hp.imp And.right And.right)⟩

theorem fails_map {L' : Type} {f : L → L'} {r : StepOut L} : (r.map f).fails = r.fails := by
  rw [Bool.eq_iff_iff,StepOut.fails_iff,StepOut.fails_iff]
  simp only [StepOut.map,List.mem_map,exists_exists_and_eq_and]
  refine exists_congr fun st => and_congr_right fun _ => ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨x,hx,eq⟩
  cases x <;> cases eq
  exact hx

/-- **An answered prefix of a stage is an admitted execution of the program.** -/
theorem Staged.sound (H : Hosted P) {p : Prefix (gate P.flat A)} (st : Staged P A p) (ok : Answers p.full) :
    ∃ rs : Th → List (StepOut L), p.rs = flatten host rs ∧ (∀ t, Run (P.env t) (P.env t).start (rs t) (p.s t)) ∧
      P.Runs rs ∧ ∃ G : Exec (ids Th Cta Clu L host) (Node p.rs), P.Executes rs G ∧ Flat G (byRank p.full p.rank) ∧
        G.Admitted := by
  obtain ⟨rs,eq,run,runs⟩ := raw H p
  have hx : P.flat.Executes (flatten host rs) (byRank p.full p.rank) := eq ▸ p.executes
  obtain ⟨G,hG,flat,_⟩ := hx.unflat
  refine ⟨rs,eq,run,runs,G,hG,flat,?_⟩
  have cta : G.cta = P.cta := flat.cta
  have clu : G.clu = P.clu := flat.clu
  have opened {e : Node p.rs} {u} (h : thd e.1 = some u) : u ∈ A := gate_quiet e h
  have name (e) : G.thOf e = thd e.1 := by rw [flat.thOf]; exact thd_of p e
  have grid {a w} (h : G.AfterGrid a w) : ∃ t u, thd a.1 = some t ∧ thd w.1 = some u ∧ Prereq P t u := by
    simpa only [name] using after_grid cta clu h
  refine flat.admitted ((p.serial ok).ranked fun _ l _ _ _ => ?_) (fun a w h => ?_) (fun a w h => ?_) ?_
  · obtain ⟨a,ha⟩ := Gen.inits p.executes l
    exact ⟨a,Gen.of_init ha⟩
  · obtain ⟨t,u,ha,hw,hp⟩ := grid h
    exact (st t u hp (opened hw)).2.rank ha hw
  · obtain ⟨-,-,-,-,_,t,u,-,-,ha,hw,hp⟩ := h
    rw [name] at ha hw
    exact (st t u ((prereq_of cta clu).mp (.inr hp)) (opened hw)).2.rank ha hw
  have ended {t u} {w : Node p.rs} (hw : G.thOf w = some u) (hp : Prereq P t u) : G.Ended (fun _ => True) t := by
    obtain ⟨ht,ex,fine,_⟩ := st t u hp (opened ((name w).symm.trans hw))
    obtain ⟨i,k,j,hj⟩ := H.exit_event hp (run t) (fun r hr => fails_map.symm.trans (fine _ (by rw [eq]; exact List.mem_map_of_mem hr)))
      ((open_exited ht).mp ex)
    obtain ⟨e,he⟩ := event_at hG hj
    exact ⟨e,trivial,.inl ⟨_,_,he⟩⟩
  refine ⟨fun w t ⟨u,hw,hp⟩ => ended hw ((prereq_of cta clu).mp (hp.imp And.right And.right)),fun w t u _ hw hp =>
    .inr ⟨ended hw ((prereq_of cta clu).mp (.inr hp)),fun g _ hg => ?_⟩⟩
  obtain ⟨u,r,k,he⟩ := hg
  exact (p.uncalled (e := g) (by rw [show p.full.ev g = (byRank p.full p.rank).ev g from rfl,← flat.ev g,he]; rfl)).elim

/-- **Where the program is defined, a stage's answered prefix can go on**: each thread not at its end has a step, and no
line of a record failed. -/
theorem Staged.defined (H : Hosted P) (hu : ¬P.Undefined) {p : Prefix (gate P.flat A)} (st : Staged P A p)
    (ok : Answers p.full) : (∀ t, ¬Exited (P.env t) (p.s t) → ∃ r z, Valid (P.flat.env t) (p.s t) r z) ∧
      ∀ t, ∀ r ∈ p.rs t, r.fails = false := by
  obtain ⟨rs,eq,run,runs,G,hx,_,adm⟩ := st.sound H ok
  constructor
  · intro t live
    by_contra no
    refine hu (Prog.OrdinaryFailure.undefined ⟨rs,runs,_,G,hx,adm,.inr ⟨t,_,run t,⟨live,fun r z hv => no ⟨r.map host.byte,z,?_⟩⟩,?_⟩⟩)
    · exact (Rename.valid (H.peers.renames t)).mpr ⟨r,hv,rfl⟩
    · rintro u i ⟨q,j,h,hc⟩
      have := p.failed u i j q (by rw [eq,ownAt_flat,h]; rfl)
      cases (show P.answer q = some none from this).symm.trans hc
  · intro t r hr
    refine Bool.eq_false_iff.mpr fun hf => hu ⟨rs,runs.issued,_,G,hx,adm,hx.failed_iff.mpr ?_⟩
    rw [eq] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rw [fails_map] at hf
    exact ⟨t,q,hq,StepOut.fails_iff.mp hf⟩

theorem Staged.steps (H : Hosted P) (hu : ¬P.Undefined) {p : Prefix (gate P.flat A)} (st : Staged P A p)
    (ok : Answers p.full) (t : Th) (live : ¬Exited ((gate P.flat A).env t) (p.s t)) :
    ∃ r z, Valid ((gate P.flat A).env t) (p.s t) r z := by
  obtain ⟨x,line⟩ := Option.ne_none_iff_exists'.mp live
  obtain ⟨r,z,hv⟩ := (st.defined H hu ok).1 t fun ex => Option.some_ne_none _ ((gate_line line).1.symm.trans ex)
  exact ⟨r,z,(gate_valid_iff line).mpr hv⟩

/-- Each thread's next line names its tensor map where its launch places one. -/
theorem Staged.placed (H : Hosted P) {p : Prefix (gate P.flat A)} (st : Staged P A p) (ok : Answers p.full) (t : Th) :
    PlacedAt (P.flat.env t) (p.s t) := by
  obtain ⟨rs,_,run,runs,G,hx,_,adm⟩ := st.sound H ok
  obtain ⟨h1,h2⟩ := H.maps rs runs hx adm t _ (run t)
  refine ⟨h1,fun r z hv v hv' x hx => ?_⟩
  obtain ⟨r,own,rfl⟩ := (Rename.valid (H.peers.renames t)).mp hv
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hv'
  obtain ⟨x,at_,rfl⟩ := List.mem_map.mp hx
  exact h2 r z own v mem x at_

theorem Staged.intact (H : Hosted P) (safe : P.Safe) {p : Prefix (gate P.flat A)} (st : Staged P A p)
    (ok : Answers p.full) : p.Intact := by
  obtain ⟨rs,_,_,runs,G,hx,flat,adm⟩ := st.sound H ok
  obtain ⟨_,bound⟩ := safe.parts.2.1
  exact p.intact_of_valid ok fun h =>
    (bound rs runs _ G hx adm).2.1 (.inr (.inr (.inr (.inl (flat.invalid.mpr h)))))

/-! ## A stop of the last stage -/

/-- The threads a prerequisite holds back have done nothing. -/
def Closed (P : Prog Th Cta Clu L Reg host) (A : Set Th) (s : Th → TState Reg) : Prop :=
  ∀ u ∉ A, ∃ t, Prereq P t u ∧ ¬(t ∈ A ∧ Exited (P.env t) (s t))

/-- What a warp gathers at an instance hangs on what is offered there alone. -/
theorem gather_eq {Q Q' : Prog Th Cta Clu L Reg} {a : Cut Q} {b : Cut Q'} {o o' : Th → Option Offer} {l : L}
    (h : ∀ q x, (∃ t, a.slot t = l ∧ (Q.env t).lane = q ∧ o t = some x) ↔ ∃ t, b.slot t = l ∧ (Q'.env t).lane = q ∧ o' t = some x) :
    a.gather o l = b.gather o' l := by
  funext q
  exact Option.ext fun x => ((a.gather_iff o).trans (h q x)).trans (b.gather_iff o').symm

open Classical in
/-- **The held threads at their first event**, beside a stop of the stage: a wave of the whole program that gives each of
them the record of its launch's start, and performs none of it. -/
theorem held_back (H : Hosted P)
    {a : Cut (gate P.flat A)} (st : Staged P A a.toPrefix) (closed : Closed P A a.s) {w : Wave a}
    (run : ∀ t ∈ w.group, t ∈ A) (out : ∀ t ∉ w.group, Exited ((gate P.flat A).env t) (a.s t)) :
    ∃ v : Wave (regate a (Set.subset_univ A) (H.fit.gate fun _ _ _ _ => trivial) fun t => gate_placed (st.placed H a.ok t)),
      v.xs = w.xs ∧ (∀ t, t ∈ v.group ↔ t ∈ w.group ∨ t ∉ A) ∧ (∀ t ∈ A, v.recOf t = w.recOf t ∧ v.dest t = w.dest t) ∧
      ∀ t ∉ A, ∃ x, x ∈ (v.recOf t).own.flatten := by
  let Q := gate P.flat Set.univ
  let a' : Cut Q := regate a (Set.subset_univ A) (H.fit.gate fun _ _ _ _ => trivial) fun t => gate_placed (st.placed H a.ok t)
  have env (t) : Q.env t = P.flat.env t := gate_env (Set.mem_univ t)
  have slot {t} (ht : t ∈ A) : a'.slot t = a.slot t := by
    change slotAt (Q.env t) (a.s t) = slotAt _ (a.s t)
    rw [env,gate_env ht]
  have first {t} (ht : t ∉ A) : Valid (Q.env t) (a.s t) ⟨[[.asyncWait .start]],[]⟩ (a.s t).adv := by
    obtain ⟨u,hp,_⟩ := closed t ht
    have line : (Q.env t).code[(a.s t).pc]? = some (none,.asyncWait .start) := by
      rw [env,gate_end ht (a.run t) (out t fun h => ht (run t h))]; exact H.first u t hp
    unfold Valid
    rw [line]
    exact ⟨.all .leftover,.all 0,rfl⟩
  have offered {t o} (h : w.offers t = some o) : t ∈ A :=
    by_contra fun ht => by simp [w.off t fun hg => ht (run t hg)] at h
  have inner {t} (ht : t ∈ A) : a.gather w.offers (a.slot t) = a'.gather w.offers (a'.slot t) := by
    rw [slot ht]
    exact gather_eq fun q o => exists_congr fun u =>
      ⟨fun ⟨hs,hl,ho⟩ => ⟨(slot (offered ho)).trans hs,hl,ho⟩,fun ⟨hs,hl,ho⟩ => ⟨(slot (offered ho)).symm.trans hs,hl,ho⟩⟩
  refine ⟨{
    group := w.group ∪ Finset.univ.filter (· ∉ A)
    offers := w.offers
    recOf := fun t => if t ∈ A then w.recOf t else ⟨[[.asyncWait .start]],[]⟩
    dest := fun t => if t ∈ A then w.dest t else (a.s t).adv
    xs := w.xs
    on := fun t ht => ?_
    off := fun t ht => w.off t fun h => ht (Finset.mem_union_left _ h)
    frames := fun t ht => ?_
    quiet := fun t ht => w.quiet t fun h => ht (Finset.mem_union_left _ h) },rfl,fun t => by simp,
    fun t ht => ⟨ite_eq_left ht,ite_eq_left ht⟩,fun t ht => ⟨.asyncWait .start,by simp [ht]⟩⟩
  · by_cases hA : t ∈ A
    · have on_ := w.on t ((Finset.mem_union.mp ht).resolve_right (by simp [hA]))
      simp only [ite_eq_left hA]
      refine ⟨?_,fun o ho => ?_,fun l o y => ?_,on_.failed,on_.called⟩
      · change Valid (Q.env t) _ _ _
        rw [env,← gate_env hA]
        exact on_.valid
      · have := on_.named o ho
        change (lineMask (Q.env t) (a.s t)).testBit _
        rw [env,← gate_env (Q := P.flat) hA]
        exact this
      · rw [on_.meets]
        change _ ↔ a'.slot t = l ∧ w.offers t = some o ∧ y = a'.gather w.offers l
        rw [slot hA]
        refine and_congr_right fun eq => ?_
        rw [← eq,inner hA,slot hA]
    · simp only [ite_eq_right hA]
      have none' : w.offers t = none := by_contra fun h => hA (offered (Option.ne_none_iff_exists'.mp h).choose_spec)
      exact ⟨first hA,by simp [none'],by simp [none'],by simp,by simp⟩
  · by_cases hA : t ∈ A
    · have hw := (Finset.mem_union.mp ht).resolve_right (by simp [hA])
      simpa only [ite_eq_left hA] using w.frames t hw
    · rw [w.quiet t fun h => hA (run t h)]
      exact List.nil_prefix

omit [Fintype Th] in
/-- An event done, in the execution of those alone. -/
theorem done_own {E : Type} {G : Exec (ids Th Cta Clu L host) E} {D : E → Prop}
    {K : Exec (ids Th Cta Clu L host) {e // D e}} (hK : ∀ x, (K.ev x).mapE Subtype.val = G.ev x.1) (e : {e // D e}) {t r k x} :
    K.ev e = .own t r k x ↔ G.ev e.1 = .own t r k x := by
  rw [← hK e]; cases K.ev e <;> simp [Event.mapE]

omit [Fintype Th] in
theorem done_thread {E : Type} {G : Exec (ids Th Cta Clu L host) E} {D : E → Prop}
    {K : Exec (ids Th Cta Clu L host) {e // D e}} (hK : ∀ x, (K.ev x).mapE Subtype.val = G.ev x.1) (e : {e // D e}) :
    K.thOf e = G.thOf e.1 := by
  unfold Exec.thOf
  rw [← hK e]
  cases K.ev e with
  | unit i _ => simp only [Event.mapE]; rw [← hK i]; cases K.ev i <;> rfl
  | _ => rfl

omit [Inhabited L] in
/-- An exit is recorded at an `exit` line, and alone. -/
theorem exit_line {e : Env Reg L} {s z : TState Reg} {r : StepOut L} (hv : Valid e s r z) (hx : Ev.exit ∈ r.own.flatten) :
    (∃ g, e.code[s.pc]? = some (g,.exit)) ∧ r = ⟨[[.exit]],[]⟩ := by
  unfold Valid at hv
  split at hv
  swap
  · exact hv.elim
  rename_i g i line
  obtain ⟨_,_,hv⟩ := hv
  by_cases he : i = .exit
  · subst he
    rcases step_exit hv with ⟨rfl,_⟩ | rfl
    · exact ⟨⟨g,line⟩,rfl⟩
    · simp at hx
  by_cases hi : ∀ a mb cm, i ≠ .tryCancel a mb cm
  · obtain ⟨st,hst,hx⟩ := List.mem_flatten.mp hx
    cases step_common hi he hv st hst _ hx
  · push Not at hi
    obtain ⟨_,_,_,rfl⟩ := hi
    simp only [step,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hv
    obtain ⟨_,-,hv⟩ := hv
    split at hv <;> simp [Option.bind_eq_some_iff] at hv <;> cases_type* Exists And <;> subst_vars <;> simp at hx

/-- A record that stops at a wait is no exit's. -/
theorem Stalled.no_exit {d : L → Space} {M : Mem L} {e : Env Reg L} {s z : TState Reg} {r : StepOut L} {k : Nat}
    (h : Stalled d M r k) (hv : Valid e s r z) : Ev.exit ∉ r.own.flatten := by
  intro hx
  obtain ⟨a,_,h,_⟩ := h
  have ha := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? h,List.mem_singleton_self (Ev.acc a)⟩
  rw [(exit_line hv hx).2] at ha
  simp at ha

/-- **The last stage's stop is a hang of the program**: the devices hold the launches that run, every unfinished
thread of theirs waits, and each other launch is held back at its first event. -/
theorem Staged.hangs (H : Hosted P) (hu : ¬P.Undefined) {a : Cut (gate P.flat A)} (st : Staged P A a.toPrefix)
    (whole : ∀ t u, P.clu (P.cta t) = P.clu (P.cta u) → t ∈ A → u ∈ A) (closed : Closed P A a.s) {w : Wave a}
    (stalls : w.Stalls) : P.Hangs := by
  classical
  have group : ∀ t ∈ w.group, t ∈ A := fun t h => (gate_valid (w.on t h).valid).2.resolve_right fun ⟨e,_⟩ => by
    have := (stalls.all t h).lt
    rw [e] at this
    exact Nat.not_lt_zero _ this
  have fine := (st.defined H hu a.ok).2
  obtain ⟨v,rows,crew,kept,events⟩ := held_back H st closed group stalls.out
  let p := v.extended
  let stop := v.stop
  have scan : Scan (gate P.flat Set.univ).space a.memory (Timeline.events v.xs) := by rw [rows]; exact stalls.scan
  have mem : v.finalMem = w.finalMem := by unfold Wave.finalMem; rw [rows]; rfl
  obtain ⟨ok,snap⟩ := v.part_answers scan
  have recorded {t} (h : t ∈ A) : v.recOf t = w.recOf t := (kept t h).1
  have stops (t) : stop t = ((a.rs t).length,(Timeline.column w.xs t).length) := by
    change (_,(Timeline.column v.xs t).length) = _
    rw [rows]; rfl
  have waits_ (t) (ht : t ∈ w.group) : Stalled (gate P.flat Set.univ).space v.finalMem (v.recOf t) (v.stop t).2 := by
    rw [recorded (group t ht),mem,show v.stop t = _ from stops t]
    exact stalls.all t ht
  have block (t) (ht : t ∈ w.group) : p.Blocked stop t :=
    Prefix.blocked snap (v.next ((crew t).mpr (.inl ht))) (waits_ t ht)
  have idle {t} (ht : t ∈ A) (hn : t ∉ w.group) :
      v.rs t = a.rs t ∧ v.state t = a.s t ∧ Exited (P.env t) (a.s t) := by
    have out : t ∉ v.group := fun h => ((crew t).mp h).elim hn fun h => h ht
    exact ⟨ite_eq_right out,ite_eq_right out,(open_exited ht).mp (stalls.out t hn)⟩
  have shut {t} (ht : t ∉ A) : (∀ r ∈ a.rs t, r = ⟨[],[]⟩) ∧ stop t = ((a.rs t).length,0) :=
    ⟨((gate_run (a.run t)).2 ht).1,by rw [stops,w.quiet t fun h => ht (group t h)]; rfl⟩
  obtain ⟨rs,eq,run,runs⟩ := raw H p
  have hx : P.flat.Executes (flatten host rs) p.full := eq ▸ p.executes
  obtain ⟨G,hG,flat,ans⟩ := hx.unflat
  have home : G.home = p.full.home := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := hG; exact h
  have cta : G.cta = P.cta := flat.cta
  have clu : G.clu = P.clu := flat.clu
  obtain ⟨K,hK,flatK⟩ := flat.restrict home ans (H₀ := byRank (p.part stop) (p.rank ∘ Subtype.val)) (p.performs stop)
  let D := p.done stop
  have name (e) : G.thOf e = thd e.1 := by rw [flat.thOf]; exact thd_of p e
  have after {t u} (hp : Prereq P t u) (hu : u ∈ A) : t ∈ A ∧ Exited (P.env t) (a.s t) ∧ After p t u := by
    obtain ⟨ht,ex,fine,lt⟩ := st t u hp hu
    have ex' : Exited ((gate P.flat Set.univ).env t) (a.s t) := by
      rw [gate_env (Set.mem_univ t),← gate_env ht]
      exact ex
    have here : After (regate a (Set.subset_univ A) (H.fit.gate fun _ _ _ _ => trivial)
      fun t => gate_placed (st.placed H a.ok t)).toPrefix t u := ⟨ex',fine,lt⟩
    exact ⟨ht,(open_exited ht).mp ex,here.wave v⟩
  have gone {t} (ht : t ∈ A) (hn : t ∉ w.group) {e : Node p.rs} (he : thd e.1 = some t) : D e := by
    have same := (idle ht hn).1
    obtain ⟨n,hg⟩ := e
    cases n with
    | init => cases he
    | own _ i k j =>
      cases he
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hx
      exact .inl (by change i < (a.rs t).length; rw [← same]; exact (List.getElem?_eq_some_iff.mp hr).1)
    | unit _ i k j =>
      cases he
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hx
      exact .inl (by change i < (a.rs t).length; rw [← same]; exact (List.getElem?_eq_some_iff.mp hr).1)
  have exited_out {t} (ht : t ∈ A) (ex : Exited (P.env t) (a.s t)) : t ∉ w.group := fun h =>
    Exited.no_valid ((open_exited ht).mpr ex) _ _ (w.on t h).valid
  have opened {e} (hd : D e) {u} (h : thd e.1 = some u) : u ∈ A := by
    by_contra hu
    obtain ⟨h1,h2⟩ := shut hu
    obtain ⟨n,hg⟩ := e
    obtain ⟨_,hx⟩ | hx : (∃ i k j, n = .own u i k j) ∨ ∃ i k j, n = .unit u i k j := by
      cases n <;> cases h
      exacts [.inl ⟨_,_,_,rfl⟩,.inr ⟨_,_,_,rfl⟩]
    · obtain ⟨k,j,rfl⟩ := hx
      rename_i i
      have lt : i < (a.rs u).length := by simp only [D,Prefix.done,h2] at hd; omega
      obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp hg
      obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [h1 r (List.mem_of_getElem? ((v.prior lt).symm.trans hr))] at hx
      cases hx
    · obtain ⟨i,k,j,rfl⟩ := hx
      have lt : i < (a.rs u).length := by simp only [D,Prefix.done,h2] at hd; omega
      obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp hg
      obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [h1 r (List.mem_of_getElem? ((v.prior lt).symm.trans hr))] at hx
      cases hx
  have ended {t u} (hp : Prereq P t u) (ht : t ∈ A) (ex : Exited (P.env t) (a.s t)) :
      ∃ e i k, D e ∧ G.ev e = .own t (t,i) k .exit := by
    have hn := exited_out ht ex
    obtain ⟨i,k,j,hj⟩ := H.exit_event hp (run t) (fun r hr => fails_map.symm.trans (fine t _ (by
      rw [← (idle ht hn).1,show v.rs t = _ from congrFun eq t]; exact List.mem_map_of_mem hr)))
      (show Exited _ (v.state t) by rw [(idle ht hn).2.1]; exact ex)
    obtain ⟨e,he⟩ := event_at hG hj
    exact ⟨e,_,_,gone ht hn (by rw [← name,Exec.thOf,he]),he⟩
  have over {t u} (hp : Prereq P t u) (hu : u ∈ A) : G.Ended D t := by
    obtain ⟨ht,ex,_⟩ := after hp hu
    obtain ⟨e,_,_,hd,he⟩ := ended hp ht ex
    exact ⟨e,hd,.inl ⟨_,_,he⟩⟩
  have uncalled {e} : ¬G.Triggers false e := fun ⟨_,_,_,he⟩ => p.uncalled (e := e) (by rw [← flat.ev e,he]; rfl)
  have place {e} (h : G.IsThread e) : ∃ t i z j, e.1 = .own t i z j ∧ G.cluOf e = P.clu (P.cta t) := by
    obtain ⟨t,r,k,x,he⟩ := h
    have th : thd e.1 = some t := by rw [← name,Exec.thOf,he]
    have hc : G.cluOf e = P.clu (P.cta t) := by rw [Exec.cluOf,Exec.ctaOf,Exec.thOf,he,cta,clu]
    have h0 : p.full.ev e = .own t r k (x.map host.byte) := by rw [← flat.ev e,he]; rfl
    obtain ⟨n,hg⟩ := e
    cases n with
    | init => cases th
    | own _ i z j => cases th; exact ⟨t,i,z,j,rfl,hc⟩
    | unit _ i z j =>
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hg
      rw [show p.full.ev ⟨_,hg⟩ = _ from Real.ev_unit hg hb] at h0
      cases h0
  have waits {t} (ht : t ∈ w.group) : ∃ b, G.IsThread b ∧ ¬D b ∧ thd b.1 = some t := by
    obtain ⟨b,hb,hw,_⟩ := (block t ht).wait
    have hh := (p.first stop hb hw).1
    exact ⟨b,by rw [flat.isThread]; exact hh.thread,hh.1,by rw [hb]; rfl⟩
  have pending {b} (hb : G.WaitsAt D b) (hR : ∃ t ∈ A, P.clu (P.cta t) = G.cluOf b) : p.fails stop b := by
    rw [flat.waitsAt] at hb
    obtain ⟨t,i,z,j,he,hc⟩ := place (by rw [flat.isThread]; exact hb.thread)
    obtain ⟨u,hu,eq⟩ := hR
    have ht := whole u t (eq.trans hc) hu
    have hw : t ∈ w.group := by_contra fun hn => hb.1 (gone ht hn (by rw [he]; rfl))
    obtain ⟨n,hg⟩ := b
    cases he
    obtain ⟨c,hc,rfl|h,hf⟩ := (block t hw).later p stop hg hb.1
    · exact hf
    · exact (hc.1 (hb.2.2 _ h)).elim
  have seat {e} (h : G.IsThread e) (hR : ∃ t ∈ A, P.clu (P.cta t) = G.cluOf e) : ∃ t ∈ A, thd e.1 = some t := by
    obtain ⟨t,i,z,j,he,hc⟩ := place h
    obtain ⟨u,hu,eq⟩ := hR
    exact ⟨t,whole u t (eq.trans hc) hu,by rw [he]; rfl⟩
  have at_ {e u' r k x} (he : G.ev e = .own u' r k x) (hx : x.map host.byte = x) :
      ∃ i j, e.1 = .own u' i k j ∧ ownAt p.rs u' i k j = some x := by
    have th : thd e.1 = some u' := by rw [← name,Exec.thOf,he]
    have h0 : p.full.ev e = .own u' r k (x.map host.byte) := by rw [← flat.ev e,he]; rfl
    rw [hx] at h0
    obtain ⟨n,hg⟩ := e
    cases n with
    | init => cases th
    | own _ i z j =>
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hg
      rw [show p.full.ev ⟨_,hg⟩ = _ from Real.ev_own hg hy] at h0
      cases h0
      exact ⟨i,j,rfl,hy⟩
    | unit _ i z j =>
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hg
      rw [show p.full.ev ⟨_,hg⟩ = _ from Real.ev_unit hg hy] at h0
      cases h0
  have unended {u} (hu : u ∉ A) : ∃ t, (G.Prereq t u ∨ G.InFlight t u) ∧ ¬G.Ended D t := by
    obtain ⟨t,hp,no⟩ := closed u hu
    refine ⟨t,(prereq_of cta clu).mpr hp,?_⟩
    rintro ⟨e,hd,⟨r,k,he⟩|⟨u',q,k,r,he,hr⟩⟩
    · have ht : t ∈ A := opened hd (by rw [← name,Exec.thOf,he])
      refine no ⟨ht,?_⟩
      obtain ⟨i,j,hn,hx⟩ := at_ he rfl
      by_cases hw : t ∈ w.group
      · rcases v.own_cases hx with ⟨_,old⟩ | ⟨_,_,new⟩
        · obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp old
          obtain ⟨row,hk,hj⟩ := Option.bind_eq_some_iff.mp hx
          exact (open_exited ht).mp ((Run.rare (a.run t) r (List.mem_of_getElem? hr) hk).1 (List.mem_of_getElem? hj))
        · rw [recorded ht] at new
          exact ((stalls.all t hw).no_exit (w.on t hw).valid new).elim
      · exact (idle ht hw).2.2
    · obtain ⟨i,j,hn,hx⟩ := at_ he rfl
      obtain ⟨r',hr',hx'⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨row,hk,hj⟩ := Option.bind_eq_some_iff.mp hx'
      obtain ⟨_,_,hv⟩ := run_valid (p.run u') (List.mem_of_getElem? hr')
      obtain rfl := (hv.rare hk).2 _ (List.mem_of_getElem? hj)
      have := p.failed _ _ _ _ hx
      rw [show G.answer = P.answer from ans] at hr
      cases hr.symm.trans this
  have later {x : {e // D e}} {t} (h : K.thOf x = some t) : thd x.1.1 = some t := by
    rw [← name,← done_thread hK.1 x]; exact h
  have gridK {x y : {e // D e}} (h : K.AfterGrid x y) : p.rank x.1 < p.rank y.1 := by
    obtain ⟨t,u,hx,hy,hp⟩ := after_grid (P := P) (hK.2.2.1.trans cta) (hK.2.2.2.1.trans clu) h
    exact (after hp (opened y.2 (later hy))).2.2.rank (later hx) (later hy)
  have startK {x y : {e // D e}} (h : K.LetsStart x y) : p.rank x.1 < p.rank y.1 := by
    obtain ⟨-,-,-,-,_,t,u,-,-,hx,hy,hp⟩ := h
    exact (after ((prereq_of (hK.2.2.1.trans cta) (hK.2.2.2.1.trans clu)).mp (.inr hp)) (opened y.2 (later hy))).2.2.rank (later hx) (later hy)
  have endK : K.GridsEnded := by
    have over {x : {e // D e}} {t u} (hy : K.thOf x = some u) (hp : K.Prereq t u ∨ K.InFlight t u) : K.Ended (fun _ => True) t := by
      have hp := (prereq_of (hK.2.2.1.trans cta) (hK.2.2.2.1.trans clu)).mp hp
      obtain ⟨ht,ex,_⟩ := after hp (opened x.2 (later hy))
      obtain ⟨e,_,_,hd,he⟩ := ended hp ht ex
      exact ⟨⟨e,hd⟩,trivial,.inl ⟨_,_,(done_own hK.1 ⟨e,hd⟩).mpr he⟩⟩
    exact ⟨fun x t ⟨u,hy,hp⟩ => over hy (hp.imp And.right And.right),fun x t u _ hy hp => .inr ⟨over hy (.inr hp),
      fun e _ ⟨_,_,_,he⟩ => (uncalled ⟨_,_,_,(done_own hK.1 e).mp he⟩).elim⟩⟩
  refine ⟨rs,runs.2,_,G,D,fun c => ∃ t ∈ A, P.clu (P.cta t) = c,hG,⟨?_,⟨⟨?_,?_⟩,?_⟩,?_,?_,K,hK,
    flatK.admitted (p.rank_part stop ok) (fun _ _ h => gridK h) (fun _ _ h => startK h) endK,fun b hb hR => (flat.blocked flatK b).mpr (pending hb hR)⟩,?_,?_⟩
  · intro e he
    rw [flat.isInit] at he
    obtain ⟨l,he⟩ := Real.On.isInit he
    change e = _ at he
    subst e
    trivial
  · intro e he hd
    obtain ⟨t,i,z,j,hn,hc⟩ := place he
    exact ⟨t,opened hd (by rw [hn]; rfl),hc.symm⟩
  · rintro t u ⟨v,hv,eq⟩
    rw [cta,clu] at eq
    refine ⟨fun hp => over (t := t) ((prereq_of cta clu).mp (.inl hp)) (whole v u eq hv),fun hp =>
      .inr ⟨over ((prereq_of cta clu).mp (.inr hp)) (whole v u eq hv),fun _ _ hg => (uncalled hg).elim⟩⟩
  · intro e he
    obtain ⟨t,i,z,j,hn,hc⟩ := place he
    have th : G.thOf e = some t := by rw [name,hn]; rfl
    refine ⟨fun hd => ?_,?_⟩
    rotate_left
    · rintro (⟨-,b,hb,h⟩ | ⟨t',ht',h⟩) hd
      · exact hb.1 (h.elim (· ▸ hd) fun h => p.po_done stop (flat.po ▸ h) hd)
      cases th.symm.trans ht'
      have ht : t ∈ A := opened hd (by rw [hn]; rfl)
      rcases h with ⟨-,x,u,⟨v,hx,hp⟩,no,h⟩ | ⟨out,-⟩
      · obtain rfl : v = t := by
          rcases h with rfl | ⟨_,_,_,_,_,_,_,h1,h2,-⟩
          · exact Option.some.inj (hx.symm.trans th)
          · rw [Exec.thOf,h1] at hx; rw [Exec.thOf,h2] at th
            exact Option.some.inj (hx.symm.trans th)
        exact no (over ((prereq_of cta clu).mp (hp.imp And.right And.right)) ht)
      · exact out ⟨t,ht,by rw [cta,clu]⟩
    by_cases ht : t ∈ A
    · have hw : t ∈ w.group := by_contra fun h => hd (gone ht h (by rw [hn]; rfl))
      refine .inl ⟨⟨t,ht,hc.symm⟩,?_⟩
      obtain ⟨n,hg⟩ := e
      cases hn
      obtain ⟨c,hw,h,_⟩ := (block t hw).later p stop hg hd
      exact ⟨c,by rw [flat.waitsAt]; exact hw,by rw [flat.po]; exact h⟩
    · refine .inr ⟨t,th,.inr ⟨?_,.inl (unended ht)⟩⟩
      rw [cta,clu]
      rintro ⟨u,hu,eq⟩
      exact ht (whole u t eq hu)
  · exact fun u e hd hu => (p.unit_done stop (flat.issueOf ▸ hu)).mpr hd
  · obtain ⟨t,ht⟩ := stalls.nonempty
    obtain ⟨b,hb,hd,_⟩ := waits ht
    exact ⟨b,hb,hd⟩
  · intro e t q k hd he
    obtain ⟨i,j,hn,hx⟩ := at_ he rfl
    rcases v.own_cases hx with ⟨_,old⟩ | ⟨rfl,hv,_⟩
    · obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨row,hk,hj⟩ := Option.bind_eq_some_iff.mp hx
      cases (fine t r (List.mem_of_getElem? hr)).symm.trans
        (StepOut.fails_iff.mpr ⟨row,List.mem_of_getElem? hk,List.mem_of_getElem? hj⟩)
    have lt : k < (stop t).2 := by
      simp only [D,Prefix.done,hn] at hd
      rcases hd with h | h
      · exact (lt_irrefl _ h).elim
      · exact h.2
    have hw : t ∈ w.group := ((crew t).mp hv).resolve_right fun ht => by rw [(shut ht).2] at lt; exact Nat.not_lt_zero _ lt
    have long := (waits_ t hw).lt
    obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain rfl : v.recOf t = r := Option.some.inj ((v.next hv).symm.trans hr)
    obtain ⟨row,hk,hj⟩ := Option.bind_eq_some_iff.mp hx
    refine fails_last (v.on t hv).valid row (List.mem_of_getElem? (i := k) ?_) (List.mem_of_getElem? hj)
    change k < (v.stop t).2 at lt
    rw [List.getElem?_dropLast,ite_eq_left (by omega),hk]
  · refine fun t => ⟨_,run t,fun all => .inl (Exited.no_valid ?_)⟩
    by_cases ht : t ∈ A
    · by_cases hw : t ∈ w.group
      · obtain ⟨b,_,hd,hb⟩ := waits hw
        exact (hd (all b (by rw [name]; exact hb))).elim
      · change Exited _ (v.state t)
        rw [(idle ht hw).2.1]
        exact (idle ht hw).2.2
    · have hr := v.next ((crew t).mpr (.inr ht))
      obtain ⟨x,hx⟩ := events t ht
      obtain ⟨row,hk,hj⟩ := List.mem_flatten.mp hx
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hk
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hj
      have hx : ownAt p.rs t (a.rs t).length k j = some x := by
        change ownAt v.rs t (a.rs t).length k j = _
        rw [ownAt,show (v.rs t)[(a.rs t).length]? = some (v.recOf t) from hr]
        simp [hk,hj]
      exact (ht (opened (all ⟨.own t (a.rs t).length k j,Option.isSome_iff_exists.mpr ⟨_,hx⟩⟩ (by rw [name]; rfl)) rfl)).elim

/-- **A safe program of several launches has a complete run**, with an admitted execution: whatever launches the host
makes of one another's prerequisites, on whatever devices, one memory mapped at whatever addresses. -/
theorem Hosted.realizable (H : Hosted P) (safe : P.Safe) : Realizable P := by
  classical
  obtain ⟨n,bound⟩ := safe.parts.2.1
  suffices go : ∀ m (A : Set Th), Aᶜ.ncard = m → (∀ t u, P.clu (P.cta t) = P.clu (P.cta u) → t ∈ A → u ∈ A) →
      ∀ a : Cut (gate P.flat A), Staged P A a.toPrefix → Realizable P from
    go _ ∅ rfl (fun _ _ _ h => h) (initial (H.fit.gate fun _ _ _ h => h) fun t => gate_placed (Staged.placed H (A := ∅)
      (p := nothing (H.fit.gate fun _ _ _ h => h)) (fun _ _ _ h => (Set.notMem_empty _ h).elim) (nothing_answers _) t)) fun _ _ _ h => h.elim
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hm whole a st
    obtain ⟨b,sb,last⟩ := staged_keep.finish (fun p h ok t => h.steps H safe.parts.1 ok t)
      (fun p h ok t => gate_placed (h.placed H ok t)) (fun p h ok => h.intact H safe ok)
      (fun p h ok t r hr => Bool.eq_false_iff.mp ((h.defined H safe.parts.1 ok).2 t r hr))
      (n := ∑ _ : Th, n) (fun p h ok => Finset.sum_le_sum fun t _ => by
        obtain ⟨rs,eq,_,runs,G,hx,_,adm⟩ := h.sound H ok
        rw [eq,flatten,List.length_map]
        exact (bound rs runs _ G hx adm).1 t) a st
    let B : Set Th := {u | ∀ t, Prereq P t u → t ∈ A ∧ Exited (P.env t) (b.s t)}
    have grown : A ⊆ B := fun u hu t hp => by
      obtain ⟨ht,ex,_⟩ := sb t u hp hu
      exact ⟨ht,(open_exited ht).mp ex⟩
    by_cases more : B ⊆ A
    · have closed : Closed P A b.s := fun u hu => by
        obtain ⟨t,h⟩ := not_forall.mp fun h : ∀ t, _ => hu (more h)
        exact ⟨t,Classical.not_imp.mp h⟩
      rcases last with out | ⟨w,_,stalls⟩
      · have all : ∀ k u, host.launch (P.clu (P.cta u)) = k → u ∈ A := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            rintro u rfl
            refine more fun t hp => ?_
            have ht := ih _ (H.order t u hp) t rfl
            exact ⟨ht,(open_exited ht).mp (out t)⟩
        obtain ⟨rs,_,run,runs,G,hx,_,adm⟩ := sb.sound H b.ok
        exact ⟨rs,fun t => ⟨_,run t,.inl ((open_exited (all _ t rfl)).mp (out t))⟩,runs.issued,_,G,hx,adm⟩
      · exact (safe.2 (sb.hangs H safe.parts.1 whole closed stalls)).elim
    · have part : ∀ t u, P.clu (P.cta t) = P.clu (P.cta u) → t ∈ B → u ∈ B := fun t u eq ht v hp =>
        ht v (by unfold Prereq at hp ⊢; rwa [eq])
      have fit := H.fit.gate (A := B) fun t u eq => part t u (congrArg P.clu eq)
      refine ih _ ?_ B rfl part (regate b grown fit fun t => gate_placed (sb.placed H b.ok t)) fun t u hp hu => ?_
      · rw [← hm]
        exact Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr ⟨grown,more⟩) (Set.toFinite _)
      · obtain ⟨ht,ex⟩ := hu t hp
        refine ⟨grown ht,by rw [gate_env (grown ht)]; exact ex,(sb.defined H safe.parts.1 b.ok).2 t,?_⟩
        by_cases hA : u ∈ A
        · exact (sb t u hp hA).2.2.2
        · exact fun x y _ hy _ yu => (hA (gate_quiet (p := b.toPrefix) ⟨y,hy⟩ yu)).elim

#print axioms Hosted.realizable

end Stage

end Lachesis.Exist
