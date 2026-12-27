import Kernels.GatedDelta.Code
import Kernels.GatedDelta.Tree

/-! # Nodes of the walk

The continuation receives every choice, including a rounding choice,
at most once. Neither memory coherence nor the outcome of any election
is used to prove the local step.
-/

namespace Lachesis.GatedDelta
open Front Flow

/-- Follow a tree at a PC with the live registers in b. -/
abbrev Walk (e : Env Nat Loc) :=
  Go e (fun _ _ => True) (Tree.plan e) (fun _ => True)

namespace Walk
variable {e : Env Nat Loc} {n pc m : Nat} {b : Regs}
  {q : Tree} {a : Action} {next : Told → Pick → Tree} {i : Instr Nat}

/-- The instruction has a step. Every step that passes the check
continues at the subtree for exactly that reply. -/
theorem issue (h : OfText e line Site.length 0) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, i))
    (can : ∀ s, At (fun _ => True) s pc m b → Can e s i)
    (effect : ∀ s r z u v, At (fun _ => True) s pc m b →
      Instr.step e s u v i = some (r,z) →
        a.effect m u v r ∧
        (r.fails = false → a.check u v → z.meets = m + a.meets ∧
          Tree.Follows e n z (next u v))) :
    Walk e (n+1) pc m b (.ask a next) := by
  intro s hs
  have fetch := hs.fetch h hp hc
  refine .inr (.inr ⟨(can s hs).valid fetch rfl, ?_⟩)
  intro r z hv _
  obtain ⟨u,v,hstep⟩ := took fetch rfl hv
  obtain ⟨he, cont⟩ := effect s r z u v hs hstep
  let x : Tree.Item := ⟨m, a, u, v, r⟩
  have atNode : x.AtNode s.meets a r := ⟨hs.mt.symm, rfl, rfl, hs.mt.symm ▸ he⟩
  by_cases hx : x.Good
  · obtain ⟨hm, go⟩ := cont hx.1 hx.2
    exact .inl ⟨some x, next u v, ⟨a, next, rfl, atNode, hx, by rw [hm, hs.mt], rfl⟩, go⟩
  · exact .inr ⟨some x, a, next, x, rfl, rfl, atNode, hx⟩

/-- Replacing one field reads and writes all 128 bytes. The result
must encode the updated descriptor if an encoding exists. -/
def edit (e : Env Nat Loc) (ls : List Loc) (f : MapField) (v : Nat) : Action where
  effect _ t p r :=
    r = ⟨[[.acc ⟨ls, .rmw .weak (.atom .exch [p.num 0] 128) none (t.own 0)⟩]], []⟩ ∧
    p.num 0 < 2 ^ (8 * ls.length) ∧
    ∀ bits old new, t.own 0 = .num bits → e.mapOf bits = some old → old.set f v = some new →
      e.Reads new → e.mapOf (p.num 0) = some new

theorem replace {addr src : Src Nat} {d v : Nat} {ls : List Loc} {f : MapField}
    (h : OfText e line Site.length 0) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .tmapReplace (.sp .global) addr f src))
    (ha : opd 0 b addr = some d) (hv : opd 0 b src = some v)
    (hb : e.bytes (.sp .global) 128 128 d = some ls)
    (cont : Walk e n (pc+1) m b q) :
    Walk e (n+1) pc m b (.ask (edit e ls f v) (fun _ _ => q)) := by
  apply issue h hp hc
  · intro s hs
    let t : Told := ⟨fun _ => .arrived 0, fun _ _ => .arrived 0, fun _ => none⟩
    let p : Pick := ⟨fun _ => 0, fun _ _ _ => none⟩
    refine ⟨t, p, ⟨[[.acc ⟨ls, .rmw .weak (.atom .exch [0] 128) none (.arrived 0)⟩]], []⟩, s.adv, ?_⟩
    simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hv, hb, Option.bind_eq_bind,
      Option.bind_some, t, Option.pure_def]
    simp [guard, p]
  intro s r z t p hs ht
  simp only [Instr.step, hs.kn.opd h ha, hs.kn.opd h hv, hb, Option.bind_eq_bind,
    Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨_, ⟨bound, post⟩, rfl, rfl⟩ := ht
  refine ⟨⟨rfl, bound, ?_⟩, fun _ _ => ⟨hs.mt, cont s.adv hs.next⟩⟩
  intro bits old new ht ho hn hr
  apply Or.resolve_right _ (not_not.mpr hr)
  exact post new (by simp [ht, ho, hn])

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.replace
