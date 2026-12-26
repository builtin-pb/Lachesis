import Kernels.MegaMoe.Follow
import Kernels.MegaMoe.Host
import Proofs.Kit.Safety
import Proofs.Kit.Events

/-!
# A world: what the threads have issued, and an admitted execution of it

`World` has the records of every thread, as far as they go and past any line that fails, an admitted execution of them that has with each event what comes before it in its thread, and each thread's states with the numbers that its registers are terms of (`Tape`). -/

namespace Lachesis.MegaMoe
open Front Flow Exec

/-- A thread's warp and its lane. -/
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32

structure World (k : KLaunch) (d : KDecoded) (C : Call) where
  runs : Thread k → List Rec
  E : Type
  H : Exec (ids (Thread k) Nat Nat Loc) E
  last : Thread k → State
  st : Thread k → Nat → State
  ρ : Thread k → Nat → Valuation
  set : Setup k d C
  tape : ∀ t, Tape (env k d t) (runs t) (last t) (st t) (ρ t)
  met : (k.prog d).Met runs
  he : (k.prog d).ExecutesUpTo runs H
  ha : H.Admitted
  back : ∀ {e : E} {t : Thread k} {i k' : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) k' y → ∀ {i' k'' j : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ k'' < k' → ownAt runs t i' k'' j = some z → ∃ e', H.ev e' = .own t (t, i') k'' z
  /-- With one event of a record it has all that the record's units do. -/
  units : ∀ {e : E} {t : Thread k} {n j : Nat} {y : Ev Loc}, H.ev e = .own t (t, n) j y → ∀ {r : Rec} {u j' : Nat} {b0 : Access Loc Nat .unit} {x : Ev Loc}, (runs t)[n]? = some r → (r.unit[u]?).bind (·[j']?) = some b0 → ownAt runs t n 0 u = some x →
    ∃ (e' i : E) (b : Access Loc E .unit), H.ev e' = .unit i b ∧ H.ev i = .own t (t, n) 0 x ∧ ∃ name' : E → Name (Thread k) Loc, (⟨b.fp, b.op.mapR name'⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩
  /-- It has all that the threads issued, or it is what is done where all wait, and no line of that failed. -/
  whole : (∀ t i {k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e, H.ev e = .own t (t, i) k' z) ∨ ∀ {e : E} {t r k'}, H.ev e ≠ .own t r k' .fail

variable {k : KLaunch} {d : KDecoded} {C : Call}

namespace Setup
variable (h : Setup k d C) (t : Thread k)
include h
theorem win_lt : (env k d t).window < 2 ^ 32 := by rw [h.window]; omega
theorem initials : ∀ v < 4, ((env k d t).initial v).isSome := by
  intro v hv
  change ((env k d t).start.regs v).isSome
  rw [h.initial t]
  interval_cases v <;> rfl
theorem taped {rs : List Rec} {z : State} (hr : Issues (env k d t) (env k d t).start rs z) : ∃ st ρ, Tape (env k d t) rs z st ρ :=
  tape (h.codeEq t) (h.win_lt t) rfl (h.initials t) hr
end Setup

open Classical in
/-- Whatever the threads of an admitted execution have issued is a world. -/
noncomputable def World.of (h : Setup k d C) {runs : Thread k → List Rec} (hi : (k.prog d).Issued runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted) : World k d C :=
  let z := fun t => (hi.1 t).choose
  let T := fun t => h.taped t (hi.1 t).choose_spec
  ⟨runs, E, G, z, fun t => (T t).choose, fun t => (T t).choose_spec.choose, h, fun t => (T t).choose_spec.choose_spec, hi.2.1, he.upTo, ha, fun _ _ _ _ _ _ hm => he.own_event hm, fun _ _ _ _ _ _ hr hb hx => he.unit_event hr hb hx, .inl fun _ _ _ _ _ hm => he.own_event hm⟩

/-- The execution has all that record `i` of thread `t` issued itself. -/
def World.Done (W : World k d C) (t : Thread k) (i : Nat) : Prop := ∀ {k' j : Nat} {z : Ev Loc}, ownAt W.runs t i k' j = some z → ∃ e, W.H.ev e = .own t (t, i) k' z

theorem World.done_of (W : World k d C) (h : (k.prog d).Executes W.runs W.H) (t : Thread k) (i : Nat) : W.Done t i := fun hm => h.own_event hm

end Lachesis.MegaMoe
