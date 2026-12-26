import Proofs.Kit.StepFacts
import Proofs.Kit.Loops
import Front.Kernel

/-!
# A thread's steps when its places are renamed

A thread's step never compares or inspects a location: it takes them from its environment and puts them in its record. So
the steps of an environment with its places renamed by `f` (`Env.map`) are the environment's own, each record's places
renamed (`Rename.valid`, `Rename.run`), whatever `f`, two places renamed alike included; and a record's places are among
those the environment names (`Rename.within`). `step_map` shows it instruction by instruction: the two sides are one
chain of binds, each on a value that is the other's renamed (`bind_same`, `bind_renamed`, `bind_via`).
-/

namespace Lachesis

variable {R L L' : Type} (f : L → L')

/-- The access with its bytes renamed. -/
def Access.map {Q : Type} {p : Perf} (a : Access L Q p) : Access L' Q p := ⟨a.fp.map f, a.op⟩

/-- The event with its bytes renamed. -/
def Ev.map : Ev L → Ev L'
  | .acc a => .acc (a.map f)
  | .fence g => .fence g
  | .issue c => .issue c
  | .commitGroup b => .commitGroup b
  | .launchDependents b => .launchDependents b
  | .asyncWait d => .asyncWait d
  | .meet m o i => .meet (f m) o i
  | .exit => .exit
  | .fail => .fail

/-- The record with its bytes renamed. -/
def StepOut.map (r : StepOut L) : StepOut L' := ⟨r.own.map (·.map (Ev.map f)), r.unit.map (·.map (Access.map f))⟩

@[simp] theorem StepOut.map_fail (r : StepOut L) : r.fail.map f = (r.map f).fail := by simp [StepOut.map, StepOut.fail, Ev.map]

/-- `q` is the pair `p` with its places renamed. -/
def Pair.Renames : Option (Pair L) → Option (Pair L') → Prop
  | none, none => True
  | some p, some q => q.hand = f p.hand ∧ ∀ l, q.peer (f l) = (p.peer l).map f
  | _, _ => False

set_option linter.unusedSectionVars false

namespace Rename

theorem mapM_map {α β γ : Type} (g : β → γ) (h : α → Option β) (xs : List α) :
    (xs.mapM fun x => (h x).map g) = (xs.mapM h).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, ih]
    cases h x <;> cases xs.mapM h <;> rfl

/-- Two binds on one value, the second's result renamed. -/
theorem bind_same {α β γ : Type} {x : Option α} {g : α → Option β} {h : α → Option γ} {k : γ → β}
    (eq : ∀ a, g a = (h a).map k) : x.bind g = (x.bind h).map k := by cases x <;> simp [eq]

/-- Two binds, the first on the second's value renamed. -/
theorem bind_renamed {α α' β γ : Type} {x : Option α} {m : α → α'} {g : α' → Option β} {h : α → Option γ} {k : γ → β}
    (eq : ∀ a, g (m a) = (h a).map k) : (x.map m).bind g = (x.bind h).map k := by cases x <;> simp [eq]

theorem bind_guard {β γ : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} {g : Unit → Option β} {h : Unit → Option γ}
    {k : γ → β} (hp : p ↔ q) (eq : ∀ a, g a = (h a).map k) : (guard p : Option Unit).bind g = ((guard q : Option Unit).bind h).map k := by
  by_cases hq : q <;> simp [guard, hp, hq, eq]

/-- Two binds, the first on a value that is the second's renamed. -/
theorem bind_via {α α' β γ : Type} {x : Option α} {x' : Option α'} {m : α → α'} {g : α' → Option β} {h : α → Option γ}
    {k : γ → β} (hx : x' = x.map m) (eq : ∀ a, g (m a) = (h a).map k) : x'.bind g = (x.bind h).map k :=
  hx ▸ bind_renamed eq

theorem option_mapM_map {α β γ : Type} {g : β → γ} {h : α → Option β} {h' : α → Option γ} (eq : ∀ x, h' x = (h x).map g)
    (x : Option α) : x.mapM h' = (x.mapM h).map (Option.map g) := by
  cases x with
  | none => rfl
  | some x => simp only [Option.mapM_some, eq]; cases h x <;> rfl

theorem mapM_map_congr {α β γ : Type} {g : β → γ} {h : α → Option β} {h' : α → Option γ} (eq : ∀ x, h' x = (h x).map g)
    (xs : List α) : xs.mapM h' = (xs.mapM h).map (List.map g) := by
  rw [← mapM_map]; congr 1; exact funext eq

theorem flatMapM_eq {α β : Type} (h : α → Option (List β)) (xs : List α) :
    xs.flatMapM h = (xs.mapM h).map List.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMapM_cons, List.mapM_cons, ih]
    cases h x <;> cases xs.mapM h <;> rfl

variable [DecidableEq R] (pr : Option (Pair L')) (e : Env R L)

section Fields
@[simp] theorem code : (e.map f pr).code = e.code := rfl
@[simp] theorem val (s : TState R) : s.val (e.map f pr) = s.val e := by funext x; cases x <;> rfl
@[simp] theorem locate (w al n) : (e.map f pr).locate w al n = (e.locate w al n).map f := rfl
@[simp] theorem bytes (w al k n) : (e.map f pr).bytes w al k n = (e.bytes w al k n).map (List.map f) := by
  simp only [Env.bytes, locate, Option.isSome_map, mapM_map]
  cases (e.locate w al n).isSome <;> simp
@[simp] theorem elems (w k m n) : (e.map f pr).elems w k m n = (e.elems w k m n).map (List.map (List.map f)) := by
  simp only [Env.elems, locate, Option.isSome_map, mapM_map]
  cases (e.locate w (k*m) n).isSome <;> simp
/-- A `multimem` access's footprints. -/
@[simp] theorem each (k m n) : ((e.map f pr).multi.filterMap fun g => ({ e.map f pr with locate := fun _ => g } : Env R L').elems (.sp .global) k m n).flatMap (·.zipIdx) =
    ((e.multi.filterMap fun g => ({ e with locate := fun _ => g } : Env R L).elems (.sp .global) k m n).flatMap (·.zipIdx)).map (Prod.map (List.map f) id) := by
  have one (g : Nat → Nat → Option L) : ({ e.map f pr with locate := fun _ al n => (g al n).map f } : Env R L').elems (.sp .global) k m n =
      (({ e with locate := fun _ => g } : Env R L).elems (.sp .global) k m n).map (List.map (List.map f)) := elems f pr { e with locate := fun _ => g } _ _ _ _
  have all : ((e.map f pr).multi.filterMap fun g => ({ e.map f pr with locate := fun _ => g } : Env R L').elems (.sp .global) k m n) =
      (e.multi.filterMap fun g => ({ e with locate := fun _ => g } : Env R L).elems (.sp .global) k m n).map (List.map (List.map f)) := by
    change (e.multi.map fun g al n => (g al n).map f).filterMap _ = _
    rw [List.filterMap_map, List.map_filterMap]
    exact congrArg (e.multi.filterMap ·) (funext one)
  rw [all]
  simp only [List.flatMap_map, List.map_flatMap, List.zipIdx_map]
@[simp] theorem eval (s : TState R) (g : Guard R) : g.eval (e.map f pr) s = g.eval e s := by
  rcases g with _|⟨_,_⟩ <;> rfl
@[simp] theorem iter_map (s : TState R) (d : R) (b : LoopBody R) (x : Nat) : iter (e.map f pr) s d b x = iter e s d b x := by
  unfold iter; congr 1
@[simp] theorem loop (s : TState R) (d : R) (b : LoopBody R) (p : R) (pos : Bool) :
    Cond.loop (e.map f pr) s d b p pos = Cond.loop e s d b p pos := Cond.loop_congr (funext (val f pr e))
@[simp] theorem exits (p : R) (b : Bool) : Exits (e.map f pr) p b = Exits e p b := by funext s; simp [Exits]
@[simp] theorem barId (s : TState R) (b : Src R) : s.barId (e.map f pr) b = s.barId e b := by simp [TState.barId]
@[simp] theorem dests (w : Win) (m : Option Nat) : (e.map f pr).dests w m = e.dests w m := by
  cases m with
  | none => rfl
  | some m => simp only [Env.dests, locate, Option.isSome_map]; rfl
@[simp] theorem copies (s : TState R) (dw sw dst src m) (sz : Span R) :
    (e.map f pr).copies s dw sw dst src m sz = e.copies s dw sw dst src m sz := by
  cases sz <;> simp only [Env.copies, val, locate, Option.isSome_map]
@[simp] theorem matrixOk (n i) : (e.map f pr).matrixOk n i = e.matrixOk n i := by
  simp [Env.matrixOk]
@[simp] theorem mmaOf (s : TState R) (k d o a aT b i ms sc en) :
    (e.map f pr).mmaOf s k d o a aT b i ms sc en = e.mmaOf s k d o a aT b i ms sc en := by
  simp only [Env.mmaOf, val]
@[simp] theorem mmaSyncOuts_map (m x g cs i) : mmaSyncOuts (e.map f pr) m x g cs i = mmaSyncOuts e m x g cs i := rfl
@[simp] theorem past_map (s : TState R) (i pick) : s.past (e.map f pr) i pick = s.past e i pick := rfl
@[simp] theorem rank (a : Nat) : (e.map f pr).rank a = e.rank a := rfl
@[simp] theorem everyCta : (e.map f pr).everyCta = e.everyCta := rfl
@[simp] theorem meet (m n : Nat) : (e.map f pr).meet m n = f (e.meet m n) := rfl
@[simp] theorem lane : (e.map f pr).lane = e.lane := rfl
@[simp] theorem lanes : (e.map f pr).lanes = e.lanes := rfl
@[simp] theorem peers : (e.map f pr).peers = e.peers := rfl
@[simp] theorem elected : (e.map f pr).elected = e.elected := rfl
@[simp] theorem leads : (e.map f pr).leads = e.leads := rfl
@[simp] theorem barCount (n w) : (e.map f pr).barCount n w = e.barCount n w := rfl
@[simp] theorem fields : (e.map f pr).tmap = e.tmap ∧ (e.map f pr).param = e.param ∧ (e.map f pr).mapOf = e.mapOf ∧ (e.map f pr).mapa = e.mapa ∧
    (e.map f pr).window = e.window ∧ (e.map f pr).arch = e.arch ∧ (e.map f pr).cluSize = e.cluSize ∧
    (e.map f pr).tid = e.tid ∧ (e.map f pr).wgLanes = e.wgLanes ∧ (e.map f pr).pair = pr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem reads (m : Tmap) : (e.map f pr).Reads m ↔ e.Reads m := Iff.rfl
@[simp] theorem weight_map : weight (e.map f pr) = weight e := rfl
@[simp] theorem matrixCells (k t n i) : (e.map f pr).matrixCells k t n i = (e.matrixCells k t n i).map (List.map (List.map f)) := by
  unfold Env.matrixCells
  rw [flatMapM_eq, flatMapM_eq, mapM_map_congr (g := List.map (List.map f))]
  · rw [Option.map_map, Option.map_map]; congr 1; funext x; exact (List.map_flatten ..).symm
  intro m
  refine mapM_map_congr (fun h => ?_) _
  rw [show (e.map f pr).lane = e.lane from rfl]
  obtain ⟨q, off⟩ := matrixCoord e.lane k t m h
  dsimp only
  split
  · exact bind_same fun o => bytes f pr e ..
  · rfl
@[simp] theorem tcCells (sh pk n a h) : (e.map f pr).tcCells sh pk n a h = (e.tcCells sh pk n a h).map (List.map f) := by
  simp only [Env.tcCells, ← mapM_map]
  congr 1
  funext b
  change (if tmemLane b / 32 = e.tid % wgThreads / 32 then _ else _) = _
  split <;> rfl
@[simp] theorem span (a m c) : (e.map f pr).span a m c = (e.span a m c).map (List.map f) := by
  simp only [Env.span, ← mapM_map]; rfl
end Fields

/-- A record and the state after it, the record's bytes renamed. -/
abbrev out (p : StepOut L × TState R) : StepOut L' × TState R := (p.1.map f, p.2)

abbrev evs : List (List (Ev L)) → List (List (Ev L')) := List.map (List.map (Ev.map f))

theorem syncEvs_map (s : TState R) (m x ord told) : syncEvs (e.map f pr) s m x ord told = evs f (syncEvs e s m x ord told) := rfl

theorem meetStep_map (s : TState R) (i : Instr R) (x ord told pick rest s' ok) :
    meetStep (e.map f pr) s i x ord told pick (evs f rest) s' ok = (meetStep e s i x ord told pick rest s' ok).map (out f) := by
  simp only [meetStep, val, Option.bind_eq_bind]
  refine bind_same fun _ => bind_same fun _ => bind_same fun _ => ?_
  simp only [Option.pure_def, Option.map_some, past_map]
  have eq (b : Bool) (m) : (if b = true then (⟨syncEvs (e.map f pr) s m x ord told ++ evs f rest, []⟩ : StepOut L')
      else ⟨[[meetEv (e.map f pr) s m x told.ins]], []⟩) =
      (if b = true then (⟨syncEvs e s m x ord told ++ rest, []⟩ : StepOut L) else ⟨[[meetEv e s m x told.ins]], []⟩).map f := by
    cases b
    · rfl
    · simp [StepOut.map, syncEvs_map, evs]
  have fails (b : Bool) (r : StepOut L) : (if b = true then r.map f else (r.map f).fail) = (if b = true then r else r.fail).map f := by
    cases b <;> simp
  rw [eq]
  exact congrArg some (Prod.ext (fails _ _) rfl)

theorem meetStep_via {s : TState R} {i : Instr R} {x ord told pick rest rest' s' ok} (h : rest' = evs f rest) :
    meetStep (e.map f pr) s i x ord told pick rest' s' ok = (meetStep e s i x ord told pick rest s' ok).map (out f) :=
  h ▸ meetStep_map ..

theorem tcStep_map (s : TState R) (i : Instr R) (x told pick) {rest rest'} (after)
    (h : rest' () = (rest ()).map (evs f)) :
    tcStep (e.map f pr) s i x told pick rest' (evs f after) = (tcStep e s i x told pick rest after).map (out f) := by
  have go (r) := meetStep_map f pr e s i x false told pick (r ++ after) (some s) (ArgOk x told.ins)
  simp only [evs, List.map_append] at go
  simp only [tcStep, Option.bind_eq_bind, h, leads]
  split
  · exact bind_renamed go
  · exact go []

/-! ## The two CTAs of a pair -/

/-- `c'` is the CTA `c` with its places renamed. -/
def Side.Renames (c : Side L) (c' : Side L') : Prop := c'.sh = c.sh ∧ ∀ l, c'.tm (f l) = (c.tm l).map f

theorem mapM_rel {α α' β γ : Type} {r : α → α' → Prop} {g : β → γ} {h : α → Option β} {h' : α' → Option γ}
    (eq : ∀ a a', r a a' → h' a' = (h a).map g) {xs : List α} {xs' : List α'} (hs : List.Forall₂ r xs xs') :
    xs'.mapM h' = (xs.mapM h).map (List.map g) := by
  induction hs with
  | nil => rfl
  | cons h1 _ ih => simp only [List.mapM_cons, ih, eq _ _ h1]; cases h _ <;> cases List.mapM h _ <;> rfl

theorem rel_zipIdx {α α' : Type} {r : α → α' → Prop} {xs : List α} {xs' : List α'} (hs : List.Forall₂ r xs xs') (n : Nat) :
    List.Forall₂ (fun a a' => r a.1 a'.1 ∧ a.2 = a'.2) (xs.zipIdx n) (xs'.zipIdx n) := by
  induction hs generalizing n with
  | nil => simp
  | cons h _ ih => exact .cons ⟨h, rfl⟩ (ih (n + 1))

theorem rel_pairs {α α' β : Type} {r : α → α' → Prop} {xs : List α} {xs' : List α'} (hs : List.Forall₂ r xs xs')
    (ys : List β) : List.Forall₂ (fun a a' => r a.1 a'.1 ∧ a.2 = a'.2) (xs.flatMap fun c => ys.map (c, ·))
      (xs'.flatMap fun c => ys.map (c, ·)) := by
  induction hs with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.flatMap_cons]
    refine List.rel_append ?_ ih
    clear ih
    induction ys with
    | nil => exact .nil
    | cons y ys ih => exact .cons ⟨h, rfl⟩ ih

theorem rel_get {α α' : Type} {r : α → α' → Prop} {xs : List α} {xs' : List α'} (hs : List.Forall₂ r xs xs') (i : Nat) :
    xs[i]? = none ∧ xs'[i]? = none ∨ ∃ a a', xs[i]? = some a ∧ xs'[i]? = some a' ∧ r a a' := by
  induction hs generalizing i with
  | nil => simp
  | cons h _ ih => cases i with
    | zero => exact .inr ⟨_, _, rfl, rfl, h⟩
    | succ i => simpa using ih i

variable {f} in
theorem mapM_tm {c : Side L} {c' : Side L'} (h : Side.Renames f c c') (ls : List L) :
    (ls.map f).mapM c'.tm = (ls.mapM c.tm).map (List.map f) := by
  rw [List.mapM_map]; exact mapM_map_congr h.2 ls

variable {f pr e} in
theorem side (hp : Pair.Renames f e.pair pr) : (e.map f pr).side = e.side := by
  unfold Env.side
  simp only [fields, rank]
  match e.pair, pr, hp with
  | none, none, _ => rfl
  | some p, some q, hp => rfl

variable {f pr e} in
theorem sides (hp : Pair.Renames f e.pair pr) :
    e.sides = none ∧ (e.map f pr).sides = none ∨
      ∃ ss ss', e.sides = some ss ∧ (e.map f pr).sides = some ss' ∧ List.Forall₂ (Side.Renames f) ss ss' := by
  have hs := side hp
  unfold Env.sides
  simp only [fields, rank, hs]
  match e.pair, pr, hp with
  | none, none, _ => exact .inr ⟨_, _, rfl, rfl, .cons ⟨rfl, fun _ => rfl⟩ .nil⟩
  | some p, some q, hp =>
    cases e.rank e.window with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r =>
      refine .inr ⟨_, _, rfl, rfl, ?_⟩
      refine .cons ⟨rfl, fun l => ?_⟩ (.cons ⟨rfl, fun l => ?_⟩ .nil) <;> dsimp only <;> split
      exacts [rfl, hp.2 l, rfl, hp.2 l]

variable {f pr e} in
theorem peerWait (hp : Pair.Renames f e.pair pr) (la : L) (blk c w) :
    (e.map f pr).peerWait (f la) blk c w = evs f (e.peerWait la blk c w) := by
  unfold Env.peerWait
  cases blk
  · rfl
  · simp only [fields]
    match e.pair, pr, hp with
    | none, none, _ => rfl
    | some p, some q, hp => rfl

variable {f} in
theorem mmaCells {c : Side L} {c' : Side L'} (hc : Side.Renames f c c') (x : Mma) (k h : Nat) :
    (e.map f pr).mmaCells x c'.tm k h = (e.mmaCells x c.tm k h).map (List.map f) :=
  mapM_map_congr (fun _ => bind_renamed hc.2) _

variable {f} in
theorem mmaReads {ss : List (Side L)} {ss' : List (Side L')} (hs : List.Forall₂ (Side.Renames f) ss ss') (x : Mma) (h : Nat) :
    (e.map f pr).mmaReads x ss' h = (e.mmaReads x ss h).map (List.map (Prod.map (List.map f) id)) := by
  have shared (c : Side L) (c' : Side L') (hc : Side.Renames f c c') (d : Nat) (as : Desc → List Nat) (op : AsyncOperand) :
      (((Desc.of d).bind fun dc => (as dc).mapM fun a => (c'.sh a).bind fun p => (e.map f pr).locate p.1 1 p.2).map
          fun ls => (ls, op)) =
      (((Desc.of d).bind fun dc => (as dc).mapM fun a => (c.sh a).bind fun p => e.locate p.1 1 p.2).map
          fun ls => (ls, op)).map (Prod.map (List.map f) id) := by
    rw [hc.1]
    refine Eq.trans (congrArg _ (bind_same (k := List.map f) fun dc => mapM_map_congr (fun a => bind_same fun p => rfl) _)) ?_
    simp only [Option.map_map]; rfl
  have cells {c : Side L} {c' : Side L'} (hc : Side.Renames f c c') (ts : List Nat) :
      ((ts.mapM ((e.map f pr).locate (.sp .tmem) 1)).bind fun l => l.mapM c'.tm) =
      ((ts.mapM (e.locate (.sp .tmem) 1)).bind fun l => l.mapM c.tm).map (List.map f) :=
    bind_via (mapM_map (g := f) ..) (mapM_tm hc)
  have len := hs.length_eq
  unfold Env.mmaReads
  simp only [Option.bind_eq_bind, ← len, fields]
  rcases rel_get hs h with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hc⟩ <;> rw [h1, h2]
  · rfl
  simp only [Option.bind_some]
  have own : (((e.map f pr).span x.a (x.m / ss.length) (x.kind.k * x.kind.bits / 32)).bind fun l => l.mapM c'.tm).map
      (·, AsyncOperand.tmem) = (((e.span x.a (x.m / ss.length) (x.kind.k * x.kind.bits / 32)).bind fun l => l.mapM c.tm).map
      (·, AsyncOperand.tmem)).map (Prod.map (List.map f) id) := by
    rw [span, bind_renamed (mapM_tm hc)]
    simp only [Option.map_map]; rfl
  have acc : ((e.map f pr).mmaCells x c'.tm ss.length h).map (fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) =
      ((e.mmaCells x c.tm ss.length h).map fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]).map
        (List.map (Prod.map (List.map f) id)) := by
    rw [mmaCells (f := f) pr e hc]
    cases e.mmaCells x c.tm ss.length h with
    | none => rfl
    | some ds => cases ds <;> rfl
  have none' : (pure [] : Option (List (List L' × AsyncOperand))) = Option.map (List.map (Prod.map (List.map f) id)) (pure []) := rfl
  cases x.aTmem <;> cases x.accumulate <;> cases x.scales <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    refine bind_via (by first | exact own | exact shared c c' hc ..) fun as => bind_via (mapM_rel (fun c c' hc => shared c c' hc ..) hs) fun bs =>
      bind_via (by first | exact acc | exact none') fun cs => ?_
  all_goals first
    | exact bind_via none' fun fs => by simp
    | exact bind_via (cells hc _) fun _ => bind_via (cells hc _) fun _ => by simp

variable {f pr e}

local macro "binds" : tactic => `(tactic|
  (try simp only [Instr.step, val, bytes, elems, loadStep, Option.bind_eq_bind, locate, Option.isSome_map, Option.isNone_map, List.length_map, rank, everyCta,
      dests, copies, fields, reads, Env.mbar, barId, iter_map, loop, exits, weight_map, barCount, elected, matrixOk, matrixCells, tcCells,
      span, mmaOf, mmaSyncOuts_map, lane, lanes, peers, leads, Option.pure_def]
   repeat first | refine bind_guard Iff.rfl fun _ => ?_ | with_reducible refine bind_renamed fun _ => ?_ | with_reducible refine bind_same fun _ => ?_))

local macro "done!" : tactic => `(tactic|
  (first | rfl | simp [StepOut.map, StepOut.fail, out, Ev.map, Access.map, Access.signal, List.zip_map_left, Function.comp_def, List.zipIdx_map]))

/-- What a bulk copy records, from the units of its copy, if it can be made, and its read of a map in memory. -/
theorem bulk_tail {δ : Type} (rm : List (Access L Nat .unit)) (b c : Prop) [Decidable b] [Decidable c] (ds : List δ) (op : AsyncOp) (s : TState R)
    {copy : Option (List (List (Access L Nat .unit)))} {copy' : Option (List (List (Access L' Nat .unit)))}
    (h : copy' = copy.map (List.map (List.map (Access.map f)))) :
    ((guard ((copy'.isSome ∨ b) ∧ c) : Option Unit).bind fun _ =>
      let us := copy'.getD (ds.map fun _ => rm.map (Access.map f))
      let r : StepOut L' := ⟨[us.map fun _ => .issue op], us⟩
      some (if copy'.isSome then r else r.fail, s.adv)) =
    ((guard ((copy.isSome ∨ b) ∧ c) : Option Unit).bind fun _ =>
      let us := copy.getD (ds.map fun _ => rm)
      let r : StepOut L := ⟨[us.map fun _ => .issue op], us⟩
      some (if copy.isSome then r else r.fail, s.adv)).map (out f) := by
  subst h
  cases copy with
  | none => cases ds <;> refine bind_guard (by simp) fun _ => by simp [out, StepOut.map, StepOut.fail, Ev.map]
  | some us => cases us <;> refine bind_guard (by simp) fun _ => by simp [out, StepOut.map, StepOut.fail, Ev.map, Function.comp_def]

seal meetStep tcStep in
set_option maxHeartbeats 1000000 in
theorem step_map (hp : Pair.Renames f e.pair pr) (s : TState R) (told : Told) (pick : Pick) (i : Instr R) :
    Instr.step (e.map f pr) s told pick i = (Instr.step e s told pick i).map (out f) := by
  cases i
  case ld => binds; done!
  case ldNc => binds; done!
  case st => binds; done!
  case alu => binds; done!
  case approx => binds; done!
  case unpack => binds; done!
  case createPolicy => binds; done!
  case policy => binds; done!
  case clcQuery d h ok fld => cases fld <;> (binds; done!)
  case bra => binds; done!
  case brx => binds; split <;> done!
  case fence => binds; done!
  case atom => binds; done!
  case red => binds; done!
  case multimem k m a op =>
    cases op <;> simp only [Instr.step, val, each, Option.bind_eq_bind, Option.pure_def, Option.bind_some, List.length_map] <;>
      refine bind_same fun n => bind_guard (by simp) fun _ => ?_
    case ldReduce => exact bind_guard (by simp [List.zipIdx_map, List.filter_map, Function.comp_def]) fun _ => by done!
    all_goals exact bind_same fun x => by done!
  case redAsync =>
    binds
    refine bind_via (option_mapM_map (g := List.map f) (fun m => ?_) _) fun lm => ?_
    · binds; rfl
    · cases lm <;> done!
  case stAsync => binds; done!
  case mbInit => binds; done!
  case mbInval => binds; done!
  case arrive => binds; done!
  case mbTx => binds; done!
  case test => binds; done!
  case waitLoop => binds; done!
  case spin => binds; done!
  case casSpin => binds; done!
  case activemask => binds; done!
  case mapa => binds; done!
  case cpAsync =>
    binds
    split
    · split <;> done!
    · refine bind_renamed fun _ => ?_
      split <;> done!
  case cpArrive inc mb => cases inc <;> (binds; done!)
  case cpReduce => binds; done!
  case tryCancel =>
    binds
    refine bind_via (mapM_map_congr (g := List.map (Access.map f)) (fun m => ?_) _) fun us => ?_
    · binds; done!
    · done!
  case groupCommit => binds; done!
  case launchDependents => binds; done!
  case asyncWait => binds; done!
  case commit =>
    binds
    refine bind_via (mapM_map_congr (g := List.map (Access.map f)) (fun m => ?_) _) fun us => ?_
    · binds; done!
    · done!
  case prefetchMap => binds; done!
  case tmapReplace => binds; done!
  case tmapAcquire => binds; done!
  case exit => binds; done!
  case trap => rfl
  case cluArrive => binds; exact meetStep_via f pr e rfl
  case cluWait => binds; exact meetStep_via f pr e rfl
  case barWarp => binds; exact meetStep_via f pr e rfl
  case shfl => binds; exact meetStep_via f pr e rfl
  case vote => binds; exact meetStep_via f pr e rfl
  case redux => binds; exact meetStep_via f pr e rfl
  case elect => binds; exact meetStep_via f pr e rfl
  case tcWait => binds; exact meetStep_via f pr e rfl
  case mmaSync => simp only [Instr.step]; rw [show (e.map f pr).arch = e.arch from rfl]; binds; exact meetStep_via f pr e rfl
  case bar b n fm =>
    binds
    cases fm <;> binds <;> exact meetStep_via f pr e rfl
  case ldmatrix =>
    binds
    cases e.matrixCells _ _ _ told.ins with
    | none => binds; exact meetStep_via f pr e rfl
    | some ls => binds; exact meetStep_via f pr e (by done!)
  case stmatrix =>
    binds
    cases e.matrixCells _ _ _ told.ins with
    | none => binds; exact meetStep_via f pr e rfl
    | some ls => binds; exact meetStep_via f pr e (by done!)
  case setmaxnreg =>
    binds
    refine bind_via (m := f) rfl fun l => ?_
    exact meetStep_via f pr e rfl
  case tcLd =>
    simp only [Instr.step, tcIssue]
    binds
    binds
    refine bind_via (meetStep_via f pr e (rest := []) rfl) fun _ => ?_
    done!
  case tcSt =>
    simp only [Instr.step, tcIssue]
    binds
    binds
    refine bind_via (meetStep_via f pr e (rest := []) rfl) fun _ => ?_
    done!
  case relinquish =>
    binds
    refine bind_via (m := f) rfl fun la => ?_
    rw [peerWait hp, side hp]
    exact tcStep_map _ _ _ _ _ _ _ _ _ rfl
  case dealloc =>
    binds
    refine bind_via (m := f) rfl fun la => ?_
    rw [peerWait hp, side hp]
    refine tcStep_map _ _ _ _ _ _ _ _ _ ?_
    binds
    done!
  case cpFenceProxy =>
    binds
    refine bind_via (meetStep_via f pr e (rest := []) rfl) fun _ => ?_
    binds
    split
    · binds; done!
    · done!
  case cpBulk dw sw dst src sz mb cm g =>
    simp (maxSteps := 1000000) only [Instr.step, val, Option.bind_eq_bind, locate, Option.isNone_map, rank, bytes, copies, dests, fields]
    refine bind_same fun dst => bind_same fun src => bind_same fun mb => bind_same fun _ => bind_guard Iff.rfl fun _ =>
      bind_guard Iff.rfl fun _ => ?_
    refine bind_via (m := Option.map (List.map f)) ?_ fun lm => ?_
    · cases sz <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and] <;>
        first | rfl | (cases (e.tmap _).isNone <;> simp <;> rfl)
    refine bind_same fun cm => ?_
    have reads : ((lm.map (List.map f)).toList.map fun l =>
        (⟨l, .read .weak (.feed (.map (if sw = .sp .global then src else dst))) (told.unit 0 0)⟩ : Access L' Nat .unit)) =
        (lm.toList.map fun l => ⟨l, .read .weak (.feed (.map (if sw = .sp .global then src else dst))) (told.unit 0 0)⟩).map
          (Access.map f) := by cases lm <;> rfl
    rw [reads]
    simp only [Option.isSome_map, List.length_map]
    generalize (lm.toList.map fun l =>
      (⟨l, .read .weak (.feed (.map (if sw = .sp .global then src else dst))) (told.unit 0 0)⟩ : Access L Nat .unit)) = rm
    refine bulk_tail rm _ _ _ _ s ?_
    refine bind_same fun ps => bind_via (mapM_map (g := f) ..) fun ls => mapM_map_congr (g := List.map (Access.map f)) (fun x => ?_) _
    refine bind_via (mapM_map_congr (g := f) (fun _ => bind_same fun _ => rfl) _) fun ld => ?_
    refine bind_via (mapM_map_congr (g := f) (fun _ => bind_same fun _ => rfl) _) fun lf => ?_
    refine bind_via (option_mapM_map (g := Access.map f) (fun m => ?_) _) fun sg => ?_
    · binds
      split <;> (binds; done!)
    · cases sg <;> cases lf <;> simp [Access.map]
  case mma =>
    binds
    rcases sides hp with ⟨h1, h2⟩ | ⟨ss, ss', h1, h2, hs⟩ <;> rw [h1, h2]
    · rfl
    simp only [Option.bind_some, ← hs.length_eq]
    binds
    refine bind_via (mapM_map_congr (g := List.map (Access.map f)) (fun x => ?_) _) fun us => ?_
    · refine bind_via (mmaReads pr e hs ..) fun rs => ?_
      rcases rel_get hs x with ⟨h1, h2⟩ | ⟨c, c', h1, h2, hc⟩ <;> rw [h1, h2]
      · rfl
      simp only [Option.bind_some]
      refine bind_via (mmaCells pr e hc ..) fun ds => ?_
      cases ds <;> done!
    · done!
  case tcCp =>
    binds
    rcases sides hp with ⟨h1, h2⟩ | ⟨ss, ss', h1, h2, hs⟩ <;> rw [h1, h2]
    · rfl
    simp only [Option.bind_some]
    refine bind_via (mapM_rel (g := List.map (Access.map f)) (fun x x' hx => ?_) (rel_zipIdx (rel_pairs hs _) _)) fun us => ?_
    · obtain ⟨⟨hc, h2⟩, h3⟩ := hx
      rw [hc.1, ← h2, ← h3]
      refine bind_via (m := List.map f) ?_ fun ls => ?_
      · rw [mapM_map_congr (g := List.map f) fun a => bind_same fun p => rfl]
        simp only [Option.map_map]
        congr 1; funext x; exact (List.map_flatten ..).symm
      refine bind_via (mapM_map (g := f) ..) fun ls => ?_
      refine bind_via (mapM_tm hc _) fun cs => ?_
      done!
    · done!
  case alloc =>
    binds
    refine bind_via (m := f) rfl fun la => ?_
    binds
    rcases sides hp with ⟨h1, h2⟩ | ⟨ss, ss', h1, h2, hs⟩ <;> rw [h1, h2]
    · rfl
    simp only [Option.bind_some]
    have pairs (g : L → Ev L) (g' : L' → Ev L') (h : ∀ l, g' (f l) = (g l).map f) :
        pr.toList.map (fun p => [g' p.hand]) = evs f (e.pair.toList.map fun p => [g p.hand]) := by
      match e.pair, pr, hp with
      | none, none, _ => rfl
      | some p, some q, hp => simp [evs, hp.1, h]
    have hand (c : Cmp) (j : Nat) := pairs (fun l => .acc ⟨[l], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (told.own j)⟩)
      (fun l => .acc ⟨[l], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (told.own j)⟩) fun _ => rfl
    have put (x : Nat) := pairs (fun l => .acc ⟨[l], .write (.strong .relaxed .cluster) x⟩)
      (fun l => .acc ⟨[l], .write (.strong .relaxed .cluster) x⟩) fun _ => rfl
    refine tcStep_map f pr e s _ _ told pick [[.acc ⟨[e.meet full s.meets], .read .weak (.wait (.reached (e.peers full + 1))) (told.own 6)⟩]] ?_
    simp only [side hp, hand, put, meet]
    split
    · done!
    binds
    refine bind_via (mapM_rel (g := List.map f) (fun c c' hc => bind_renamed (mapM_tm hc)) hs) fun cs => ?_
    split <;> simp [StepOut.map, out, Ev.map, Access.map, List.zip_map_left, Function.comp_def, List.map_flatten]

/-- **A renamed thread takes the renamed steps**: its steps are the thread's own, each record's bytes renamed. -/
theorem valid (hp : Pair.Renames f e.pair pr) {s s' : TState R} {r' : StepOut L'} :
    Valid (e.map f pr) s r' s' ↔ ∃ r, Valid e s r s' ∧ r' = r.map f := by
  unfold Valid
  simp only [code]
  cases e.code[s.pc]? with
  | none => simp
  | some p =>
    obtain ⟨g, i⟩ := p
    have eq (told pick) : step (e.map f pr) s told pick g i = (step e s told pick g i).map (out f) := by
      simp only [step, eval, Option.bind_eq_bind]
      refine bind_same fun b => ?_
      cases b
      · rfl
      · exact step_map hp s told pick i
    simp only [eq, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨told, pick, r, z, h, rfl, rfl⟩
      exact ⟨r, ⟨told, pick, h⟩, rfl⟩
    · rintro ⟨r, ⟨told, pick, h⟩, rfl⟩
      exact ⟨told, pick, r, _, h, rfl, rfl⟩

theorem run (hp : Pair.Renames f e.pair pr) {s s' : TState R} {rs' : List (StepOut L')} :
    Run (e.map f pr) s rs' s' ↔ ∃ rs, Run e s rs s' ∧ rs' = rs.map (StepOut.map f) := by
  induction rs' generalizing s with
  | nil => exact ⟨fun h => ⟨[], h, rfl⟩, fun ⟨rs, h, eq⟩ => by cases List.map_eq_nil_iff.mp eq.symm; exact h⟩
  | cons r' rs' ih =>
    constructor
    · rintro ⟨u, hv, h⟩
      obtain ⟨r, hv', rfl⟩ := (valid hp).mp hv
      obtain ⟨rs, h', rfl⟩ := ih.mp h
      exact ⟨r :: rs, ⟨u, hv', h'⟩, rfl⟩
    · rintro ⟨rs, h, eq⟩
      cases rs with
      | nil => cases eq
      | cons r rs =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨u, hv, h⟩ := h
        exact ⟨u, (valid hp).mpr ⟨r, hv, rfl⟩, ih.mpr ⟨rs, h, rfl⟩⟩

end Rename

theorem Env.map_map {L'' : Type} (f : L → L') (g : L' → L'') (e : Env R L) (p : Option (Pair L')) (q : Option (Pair L'')) :
    (e.map f p).map g q = e.map (g ∘ f) q := by
  simp only [Env.map, Option.map_map, List.map_map, Function.comp_def]

/-- **A step names only places its environment names**, whatever holds of these. -/
theorem Rename.within [DecidableEq R] {e : Env R L} (ok : L → Prop) (locate : ∀ w al n l, e.locate w al n = some l → ok l)
    (bar : ∀ b, ok (e.bar b)) (round : ∀ n, ok (e.round n)) (meet : ∀ m n, ok (e.meet m n)) (alloc : ∀ l, e.alloc = some l → ok l)
    (wg : ∀ l, e.wg = some l → ok l) (pair : ∀ p, e.pair = some p → ok p.hand ∧ ∀ l l', p.peer l = some l' → ok l')
    (multi : ∀ g ∈ e.multi, ∀ al n l, g al n = some l → ok l)
    {s z : TState R} {r : StepOut L} (h : Valid e s r z) : ∃ r' : StepOut {l // ok l}, r = r'.map Subtype.val := by
  let pack (o : Option L) (h : ∀ l, o = some l → ok l) : Option {l // ok l} := o.attach.map fun l => ⟨l.1, h _ l.2⟩
  have unpack (o h) : (pack o h).map Subtype.val = o := by simp [pack, Function.comp_def]
  obtain ⟨pr, ren⟩ : ∃ pr : Option (Pair {l // ok l}), Pair.Renames Subtype.val pr e.pair := by
    cases hp : e.pair with
    | none => exact ⟨none, trivial⟩
    | some p => exact ⟨some ⟨fun l => pack (p.peer l) ((pair p hp).2 l), ⟨_, (pair p hp).1⟩⟩, rfl, fun l => (unpack ..).symm⟩
  let e' : Env R {l // ok l} :=
    { e with
      locate := fun w al n => pack (e.locate w al n) (locate w al n)
      multi := e.multi.attach.map fun g al n => pack (g.1 al n) (multi g.1 g.2 al n), bar := fun b => ⟨_, bar b⟩, round := fun n => ⟨_, round n⟩
      meet := fun m n => ⟨_, meet m n⟩, alloc := pack e.alloc alloc, wg := pack e.wg wg, pair := pr }
  have eq : e'.map Subtype.val e.pair = e := by
    simp only [Env.map, e', unpack, List.map_map, Function.comp_def]
    rw [show (e.multi.attach.map fun g al n => g.1 al n) = e.multi from List.attach_map_subtype_val _]
  rw [← eq] at h
  obtain ⟨r', _, h⟩ := (Rename.valid (e := e') ren).mp h
  exact ⟨r', h⟩

#print axioms Rename.run
#print axioms Rename.within

end Lachesis
