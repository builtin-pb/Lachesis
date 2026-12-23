import Proofs.Snapshot.Shared.Project.Block
import Proofs.Snapshot.Fp8Gemm.Program
import Proofs.Snapshot.Shared.Decode.Parse

/-!
# Scheduler cuts

The live state is the lane and the three two-slot cursors. Split on
two lane comparisons and the status bit of the returned word. The
lane number, slot and parity remain symbolic.
-/

namespace Lachesis.Gemm.Scheduler

open Project Flow

inductive Duty | leader | sender | observer
  deriving DecidableEq, Repr

def Duty.arm : Duty → Bool
  | .observer => false
  | _ => true

def Duty.leads : Duty → Bool
  | .leader => true
  | _ => false

def duty (l : Nat) := if l = 0 then Duty.leader else if l < 4 then Duty.sender else Duty.observer

def initial : Block where
  pc := 718
  inputs := [(132,some (.var 132))]
  outputs := [132,605,606,607,608,609,610,611]
  bound := 10
  stop _ pc := pc == 726
  args := { window := 0 }

def nonzero : Term := .binary (.setp .ne 32 false) (.var 132) (.lit 0)

def specialize (d : Duty) (t : Term) : Term :=
  if t = nonzero then .lit (!d.leads).toNat else t

def body (d : Duty) (ok : Bool) : Block where
  pc := 726
  inputs :=
    [(132,some (.var 132)),(605,some (.lit d.arm.toNat)),
     (606,some (.var 3)),(607,some (.var 1)),(608,some (.var 1)),
     (609,some (.var 2)),(610,some (.var 1)),(611,some (.var 2))]
  outputs := initial.outputs
  bound := 70
  stop k pc := k != 70 && (pc == 726 || pc == 792)
  args := { window := 0, reduce := specialize d, test := fun _ => ok }

def drain : Block where
  pc := 792
  inputs := [(606,some (.var 3)),(607,some (.var 1))]
  outputs := []
  bound := 20
  stop _ pc := pc == 1853
  args := { window := 0 }

set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

noncomputable def entry : Residual := by_elab Project.propose text initial
noncomputable def finish : Residual := by_elab Project.propose text drain

noncomputable def turn : Duty → Bool → Residual
  | .leader, true => by_elab Project.propose text (body .leader true)
  | .leader, false => by_elab Project.propose text (body .leader false)
  | .sender, true => by_elab Project.propose text (body .sender true)
  | .sender, false => by_elab Project.propose text (body .sender false)
  | .observer, true => by_elab Project.propose text (body .observer true)
  | .observer, false => by_elab Project.propose text (body .observer false)

theorem enter : initial.check program.body.toArray = some entry := by by_reduction

theorem leave : drain.check program.body.toArray = some finish := by by_reduction

theorem step (d : Duty) (ok : Bool) :
    (body d ok).check program.body.toArray = some (turn d ok) := by
  cases d <;> cases ok <;> by_reduction

end Lachesis.Gemm.Scheduler
