import Kernels.FA4Causal.Trace
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Lines
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Ordinary

/-! # A thread's run against its trace

`script` makes a plan (`Proofs/Kit/Flow/Plan`) of a list of entries, as long as what the thread reads of the host's bytes, of the scheduler's answers and of the handle, and hears at its meetings, is right. `follow` reads it along a run.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-- An entry, and how many meetings came before it. -/
structure Item extends Entry where
  m : Nat

/-- The entries `F`, the first after `m` meetings. -/
def items : Nat → List Entry → List Item
  | _, [] => []
  | m, a :: F => ⟨a, m⟩ :: items (m + a.act.meets) F

variable (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k)

/-- Record `r` is entry `x`'s. -/
abbrev Is (x : Item) (r : Rec) : Prop := Did k q t.1 (wp t) (ln t) x.m x.act r
abbrev Looks (x : Item) (r : Rec) : Prop := Shape k q t.1 (wp t) (ln t) x.m x.act r
/-- What it was told is as it should be. -/
def Ok (x : Item) (r : Rec) : Prop := Right t.1 (wp t) x.m x.act r ∧ Heeds x.act r

/-- A meeting that failed: its record has no access of the thread. -/
def Bad (a : Act) (r : Rec) : Prop := a.site.isSome ∧ ∀ st ∈ r.own, ∀ y, Ev.acc y ∉ st

/-- The plan: the entries still to come. A record's tag is its entry, if it has one. -/
def script : Plan Loc (List Entry) (Option Item) where
  does m F r tg m' F' := match tg with
    | none => Quiet r ∧ Heard k d r ∧ m' = m ∧ F' = F
    | some x => F = x.toEntry :: F' ∧ x.m = m ∧ Is k q t x r ∧ Ok k t x r ∧ m' = m + x.act.meets
  ends F s := F = [] ∧ Exited (env k d t) s
  stops m F r tg := match tg with
    | none => Quiet r ∧ ¬Heard k d r
    | some x => (∃ F', F = x.toEntry :: F') ∧ x.m = m ∧ Looks k q t x r ∧ ¬Ok k t x r ∧ (Bad x.act r → r.fails = true)
  idle := none
  idles m F := ⟨⟨rfl, .inl rfl⟩, fun _ h => (by cases h), rfl, rfl⟩

abbrev Sim (n : Nat) (s : State) (F : List Entry) : Prop := Flow.Sim (env k d t) (fun _ _ => True) (script k d q t) n s F

/-! ## Following a run -/

/-- The records `rs`, beside the entries `F`: each record is quiet (`none`) or the next entry's, up to the entries `F'`, and as it should be. -/
structure Path (F : List Item) (rs : List Rec) (ts : List (Option Item)) (F' : List Item) : Prop where
  split : F = ts.filterMap id ++ F' ∧ ts.length = rs.length
  «at» : ∀ {i : Nat} {r : Rec}, rs[i]? = some r → (ts[i]? = some none ∧ Quiet r ∧ Heard k d r) ∨ ∃ x ∈ F, ts[i]? = some (some x) ∧ Is k q t x r ∧ Ok k t x r

/-- How a run ends that has been as it should: it goes on or has exited, everything behind it; or its next record is not as it should be. -/
inductive Ends (s : State) : List Rec → List Item → Prop
  | live {F} (hv : ∃ r z, Valid (env k d t) s r z) : Ends s [] F
  | over (hx : Exited (env k d t) s) : Ends s [] []
  | untold {r rs F} (h : Quiet r) (o : ¬Heard k d r) : Ends s (r :: rs) F
  | wrong {x r rs F} (h : Looks k q t x r) (o : ¬Ok k t x r) (hb : Bad x.act r → r.fails = true) : Ends s (r :: rs) (x :: F)

variable {k d q t}

theorem Quiet.passes {r : Rec} (h : Quiet r) : r.fails = false := by
  obtain ⟨-, h | ⟨st, h, hx⟩⟩ := h
  · simp [StepOut.fails, h]
  · simp only [StepOut.fails, h, List.any_cons, List.any_nil, Bool.or_false]
    refine List.any_eq_false.2 fun x hm => ?_
    have := hx x hm
    cases x <;> simp <;> exact this

theorem Did.passes {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) : r.fails = false := by
  cases h with
  | bar => rename_i waits _ _ _; cases waits <;> simp [StepOut.fails, met]
  | _ => simp [StepOut.fails, met, allocLast, allocAgain]

/-- A run as it should be holds no failure. -/
theorem Path.passes {F F' : List Item} {rs : List Rec} {ts : List (Option Item)} (h : Path k d q t F rs ts F') (r : Rec) (hr : r ∈ rs) : r.fails = false := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  rcases h.at hi with ⟨-, h, -⟩ | ⟨_, -, -, h, -⟩
  exacts [h.passes, h.passes]

theorem Path.quiet {F F' : List Item} {rs : List Rec} {ts : List (Option Item)} {r : Rec} (h : Quiet r) (o : Heard k d r) (p : Path k d q t F rs ts F') : Path k d q t F (r :: rs) (none :: ts) F' where
  split := ⟨p.split.1, congrArg (· + 1) p.split.2⟩
  «at» {i} _ hr := by
    cases i with
    | zero => cases hr; exact .inl ⟨rfl, h, o⟩
    | succ i => exact p.at (i := i) hr

theorem Path.did {F F' : List Item} {rs : List Rec} {ts : List (Option Item)} {x : Item} {r : Rec} (h : Is k q t x r) (o : Ok k t x r) (p : Path k d q t F rs ts F') : Path k d q t (x :: F) (r :: rs) (some x :: ts) F' where
  split := ⟨congrArg (x :: ·) p.split.1, congrArg (· + 1) p.split.2⟩
  «at» {i} _ hr := by
    cases i with
    | zero => cases hr; exact .inr ⟨x, .head _, rfl, h, o⟩
    | succ i => exact (p.at (i := i) hr).imp_right fun ⟨y, hy, h⟩ => ⟨y, .tail _ hy, h⟩

/-- A path of the plan, read along the entries. -/
theorem script_path {m m' : Nat} {F G : List Entry} {rs : List Rec} {ts : List (Option Item)} (p : (script k d q t).Path m F rs ts m' G) : Path k d q t (items m F) rs ts (items m' G) := by
  induction p with
  | nil => exact ⟨⟨rfl, rfl⟩, by simp⟩
  | skip h => exact h.elim
  | @does m F r tg m' F' rs ts m'' G h p ih =>
    cases tg with
    | none => obtain ⟨h1, h2, rfl, rfl⟩ := h; exact ih.quiet h1 h2
    | some x =>
      obtain ⟨rfl, rfl, h1, h2, rfl⟩ := h
      exact ih.did h1 h2

theorem follow {n : Nat} {rs : List Rec} {s z : State} {F : List Entry} (h : Sim k d q t n s F) (hr : Run (env k d t) s rs z) :
    ∃ pre post ts F', rs = pre ++ post ∧ pre.length ≤ n ∧ Path k d q t (items s.meets F) pre ts F' ∧ Ends k d q t z post F' := by
  obtain ⟨pre, post, ts, m, G, h1, h2, p, h3⟩ := h.follow (runP_of (fun _ _ => trivial) hr)
  refine ⟨pre, post, ts, _, h1, h2, script_path p, ?_⟩
  rcases h3 with ⟨rfl, hv | ⟨rfl, hx⟩⟩ | ⟨-, r, post, tg, rfl, h3⟩
  · exact .live hv
  · exact .over hx
  · cases tg with
    | none => exact .untold h3.1 h3.2
    | some x => obtain ⟨⟨F1, rfl⟩, rfl, h5, h6, h7⟩ := h3; exact .wrong h5 h6 h7

end Lachesis.FA4Causal
