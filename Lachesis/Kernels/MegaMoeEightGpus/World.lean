import Kernels.MegaMoeEightGpus.Follow
import Kernels.MegaMoeEightGpus.Run

/-!
# A world: a run looked at from one kernel

`World k C` has a run and, for each thread of kernel launch `k`, its states with the numbers that its registers are terms of (`Tape`). The other launches' events are in the same execution; `World.to` looks at the same run from another kernel. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Exec

/-- A thread's warp and its lane. -/
abbrev wp {k : Job} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : Job} (t : Thread k) : Nat := t.2.val % 32

structure World (k : Job) (C : Calls) where
  X : Run k.S C
  set : Setup k C
  last : Thread k → State
  st : Thread k → Nat → State
  ρ : Thread k → Nat → Valuation
  tape : ∀ t : Thread k, Tape (env k t) (X.all t) (last t) (st t) (ρ t)

variable {k : Job} {C : Calls}

namespace World
variable (W : World k C)
/-- What a thread of the launch issued. -/
abbrev runs (t : Thread k) : List Rec := W.X.all t
abbrev E := W.X.E
abbrev H := W.X.H
theorem met : k.prog.Met W.X.all := W.X.met
theorem he : k.prog.ExecutesUpTo W.X.all W.H := W.X.he
theorem ha : W.H.Admitted := W.X.ha
theorem back {e : W.E} {t : Thread k} {i k' : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) k' y) {i' k'' j : Nat} {z : Ev Loc} (hi : i' < i ∨ i' = i ∧ k'' < k') (hz : ownAt W.X.all t i' k'' j = some z) : ∃ e', W.H.ev e' = .own t (t, i') k'' z := W.X.back h hi hz
end World

namespace Setup
variable (h : Setup k C) (t : Thread k)
include h
theorem win_lt : (env k t).window < 2 ^ 32 := by rw [h.window]; omega
theorem initials : ∀ v < 4, ((env k t).initial v).isSome := by
  intro v hv
  change ((env k t).start.regs v).isSome
  rw [h.initial t]
  interval_cases v <;> rfl
theorem taped {rs : List Rec} {z : State} (hr : Issues (env k t) (env k t).start rs z) : ∃ st ρ, Tape (env k t) rs z st ρ :=
  tape (h.text t) (h.win_lt t) (h.initials t) hr
end Setup

open Classical in
/-- A run looked at from one of its kernels. -/
noncomputable def Run.at (X : Run k.S C) (h : Setup k C) : World k C :=
  let z := fun t : Thread k => (X.issues t).choose
  let T := fun t : Thread k => h.taped t (X.issues t).choose_spec
  ⟨X, h, z, fun t => (T t).choose, fun t => (T t).choose_spec.choose, fun t => (T t).choose_spec.choose_spec⟩

/-- The same run from another kernel. -/
noncomputable def World.to (W : World k C) (κ : Fin k.S.launches.length) (h : Setup ⟨k.S, κ⟩ C) : World ⟨k.S, κ⟩ C := Run.at (k := ⟨k.S, κ⟩) W.X h

/-- The execution has all that record `i` of thread `t` issued itself. -/
def World.Done (W : World k C) (t : Thread k) (i : Nat) : Prop := ∀ {k' j : Nat} {z : Ev Loc}, ownAt W.X.all t i k' j = some z → ∃ e, W.H.ev e = .own t (t, i) k' z

theorem World.done_of (W : World k C) (h : k.prog.Executes W.X.all W.H) (t : Thread k) (i : Nat) : W.Done t i := fun hm => h.own_event hm

end Lachesis.MegaMoeEightGpus
