import Kernels.MegaMoe.Stage
import Kernels.MegaMoe.Others1

/-! # What each wait among the tasks lacks

A run has stopped for good. For each kind of wait among the tasks: who halts there lacks something of another warp, and that warp has a lane that halts (`Real`) before it has given it. How far a thread has come is said by its rounds (`rnd`, or `cnt … 1270` for the scheduler) and its steps (`stp`). -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The steps' waits. -/
def stepLs : List Nat := [1500, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554, 5879, 5889, 5899, 5909, 5919]
/-- The epilogue's barriers. -/
def barsE : List Nat := [3427, 3580, 4063, 4215, 4702, 4854, 5050, 5142, 5196, 5288, 5346, 4903, 5393]

namespace World
/-- Thread `t` halts at record `i`, at one of the tasks' waits, not at its warp's meeting. -/
def Real (W : World k d C) (t : Thread k) (i : Nat) : Prop := W.pc t i ∈ taskLs ∧ ∃ j a, W.Halts t i j a ∧ ¬W.AtMeet t i a
/-- The scheduler of `t`'s pair. -/
def Sched (t : Thread k) : Prop := wp t = 7 ∧ rk t = 0
/-- A scheduler's lane at the gate of round `n`. -/
def AtGate (W : World k d C) (t : Thread k) (i n : Nat) : Prop := Sched t ∧ (W.pc t i = 2674 ∨ W.pc t i = 2677) ∧ cnt (W.st t) 1270 i = n + 1
end World
end Lachesis.MegaMoe
