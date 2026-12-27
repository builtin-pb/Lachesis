import Kernels.GatedDelta.Setup
import Kernels.GatedDelta.Protocol
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Ordinary

/-! # A thread's actions

A node records what an instruction does at its operands. Its children
are indexed by the model's reply and choices. In particular a numerical
choice used twice in a later computation has one binder. Silent steps
move no cursor. A path can end at any node or at a record that still
needs justification from the other threads.
-/

namespace Lachesis.GatedDelta
open Front Flow

/-- An action's contribution to the barrier history, if any, and its
effect. The check is what must be learned from an admitted execution
in order to continue with this reply. -/
structure Action where
  tick : Option MbOp := none
  effect : Nat → Told → Pick → Rec → Prop
  check : Told → Pick → Prop := fun _ _ => True
  meets : Nat := 0

inductive Tree
  | done
  | ask (act : Action) (next : Told → Pick → Tree)

namespace Tree

/-- An action with its result, its record and the number of meetings
before it. -/
structure Item where
  m : Nat
  act : Action
  told : Told
  pick : Pick
  recd : Rec

def Item.Good (x : Item) : Prop :=
  x.recd.fails = false ∧ x.act.check x.told x.pick

def Item.AtNode (x : Item) (m : Nat) (a : Action) (r : Rec) : Prop :=
  x.m = m ∧ x.act = a ∧ x.recd = r ∧ a.effect m x.told x.pick r

def plan (e : Env Nat Loc) : Plan Loc Tree (Option Item) where
  does m q r tg m' q' := match tg with
    | none => r = ⟨[], []⟩ ∧ m' = m ∧ q' = q
    | some x => ∃ a next, q = .ask a next ∧ x.AtNode m a r ∧ x.Good ∧
        m' = m + a.meets ∧ q' = next x.told x.pick
  ends q s := q = .done ∧ Exited e s
  stops m q r tg := ∃ a next x, q = .ask a next ∧ tg = some x ∧ x.AtNode m a r ∧ ¬x.Good
  idle := none
  idles _ _ := ⟨rfl, rfl, rfl⟩

variable {e : Env Nat Loc} {q q' : Tree} {r : Rec} {m n : Nat}
    {rs : List Rec} {ts : List (Option Item)} {s z : State}

abbrev Follows (e : Env Nat Loc) := Flow.Sim e (fun _ _ => True) (plan e)

/-- A trace of actions, dropping precisely the silent records. -/
inductive Trace : Nat → Tree → List Item → Nat → Tree → Prop
  | nil {q : Tree} {m : Nat} : Trace m q [] m q
  | cons {a : Action} {next : Told → Pick → Tree} {x : Item} {xs : List Item} {q' : Tree} {n : Nat}
      (h : x.act = a) (he : a.effect x.m x.told x.pick x.recd) (good : x.Good)
      (rest : Trace (x.m + a.meets) (next x.told x.pick) xs n q') :
      Trace x.m (.ask a next) (x::xs) n q'

theorem trace (p : (plan e).Path m q rs ts n q') :
    Trace m q (ts.filterMap id) n q' := by
  induction p with
  | nil => exact .nil
  | skip h _ _ => exact False.elim h
  | @does m q r tag l u rs ts n q' h _ ih =>
    cases tag with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ih
    | some x =>
      obtain ⟨a, next, rfl, ⟨rfl, ha, rfl, he⟩, good, rfl, rfl⟩ := h
      exact .cons ha he good ih

theorem records (p : (plan e).Path m q rs ts n q') :
    rs.length = ts.length ∧
    ∀ (i : Nat) (r : Rec), rs[i]? = some r →
      (ts[i]? = some none ∧ r = ⟨[], []⟩) ∨
        ∃ x : Item, ts[i]? = some (some x) ∧ x.recd = r ∧ x.Good := by
  induction p with
  | nil => exact ⟨rfl, by simp⟩
  | skip h _ _ => exact False.elim h
  | @does m q r tag _ _ _ _ _ _ h _ ih =>
    refine ⟨congrArg Nat.succ ih.1, ?_⟩
    rintro (_|i) y hy
    · cases hy
      cases tag with
      | none => exact .inl ⟨rfl, h.1⟩
      | some x =>
        obtain ⟨a, f, _, hat, ok, _⟩ := h
        exact .inr ⟨x, rfl, hat.2.2.1, ok⟩
    · exact ih.2 i y hy

/-- A step-less line in the issue stream cannot skip a node. -/
private theorem front (h : Issues e s rs z) :
    ∃ pre post u, rs = pre ++ post ∧ Run e s pre u ∧
      ((post = [] ∧ u = z) ∨ Prog.NoStep e u) := by
  induction rs generalizing s with
  | nil => exact ⟨[], [], s, rfl, rfl, .inl ⟨rfl, Eq.symm h⟩⟩
  | cons r rs ih =>
    obtain ⟨w, hv | hf, h⟩ := h
    · obtain ⟨pre, post, u, rfl, hi, he⟩ := ih h
      exact ⟨r :: pre, post, u, rfl, ⟨w, hv, hi⟩, he⟩
    · exact ⟨[], r :: rs, s, rfl, rfl, .inr hf.noStep⟩

/-- Every issued prefix follows the tree up to its first outstanding
check. This includes a prefix containing failure records. -/
theorem walk (sim : Follows e n s q) (h : Issues e s rs z) :
    ∃ pre post tags m q', rs = pre ++ post ∧ pre.length ≤ n ∧
      (plan e).Path s.meets q pre tags m q' ∧
      ((post = [] ∧ Run e s pre z ∧ ((∃ r y, Valid e z r y) ∨ q' = .done ∧ Exited e z)) ∨
        pre.length < n ∧ ∃ r tail tg, post = r :: tail ∧ (plan e).stops m q' r tg) := by
  obtain ⟨p, tail, u, rfl, run, stop⟩ := front h
  obtain ⟨pre, post, tags, m, q', rfl, bound, path, hdone⟩ :=
    sim.follow (runP_of (fun _ _ => trivial) run)
  refine ⟨pre, post ++ tail, tags, m, q', List.append_assoc .., bound, path, ?_⟩
  rcases hdone with ⟨rfl, more⟩ | ⟨lt, r, rest, tg, rfl, bad⟩
  · rcases stop with ⟨rfl, rfl⟩ | stuck
    · exact .inl ⟨rfl, by simpa using run, more⟩
    · exfalso
      rcases more with ⟨r, y, hv⟩ | hx
      · exact stuck.2 r y hv
      · exact stuck.1 hx.2
  · exact .inr ⟨lt, r, rest ++ tail, tg, rfl, bad⟩

end Tree
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.walk
