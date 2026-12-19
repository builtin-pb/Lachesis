import Proofs.Kit.Barriers.Program.Reach
import Proofs.Kit.Barriers.Access.Start
import Proofs.FA4Clc.Maps
import Proofs.Kit.Barriers.Phase.Opening

/-! # Launch and initialization of the barrier words -/

namespace Lachesis.FA4Clc.Proof
open Exec.Protocol Front Flow Flow.Barriers

def counters := [2336,2344]

def shared := offsets ++ counters

def setup (d : KDecoded) : Bool :=
  d.sregs[0]? == some (.tid .x) && singleShared d == some ("__dynamic_shmem__0",1024) &&
    descriptors d && beforeCommit.check d.body

structure Checked (d : KDecoded) (g : Schedule Cut LocalWord Nat) : Prop where
  ready : description.Evidence d g
  opening : Startup description.crew .boot g 0 1 shared
  maps : descriptors d
  after : beforeCommit.check d.body
  blocks : ∀ ℓ : KLaunch, ℓ.block = (512,1,1) → ℓ.cluster = (1,1,1) → Blocks description d ℓ "__dynamic_shmem__0" .exit
  generated : ∃ p rows, compile description.control d.body budget.liveness = some p ∧
    description.sketch.generate p budget.discovery = .ok rows ∧ g = description.sketch.graph rows

def audit (d : KDecoded)
    (extra : Program → Schedule Cut LocalWord Nat → List Cut → Bool := fun _ _ _ => true) :=
  setup d && description.check budget d fun p g states =>
    description.crew.startup .boot 0 1 shared g states && extra p g states

theorem checked {d : KDecoded} {extra} (unpaired : d.paired = false) (h : audit d extra) :
    ∃ g, Checked d g ∧ ∃ p states, compile description.control d.body budget.liveness = some p ∧
      broadcasts d p ∧ extra p g states := by
  simp only [audit,setup,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨tid,array⟩,maps⟩,after⟩,test⟩ := h
  obtain ⟨p,rows,hp,hg,bc,ok,ready⟩ := description.selects test
  obtain ⟨init,ex⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨_,⟨ready,Crew.startup_ok init,maps,after,?_,⟨p,rows,hp,hg,rfl⟩⟩,p,_,hp,bc,ex⟩
  intro ℓ block single
  exact Blocks.of_tid ⟨single,unpaired⟩ tid array block (Nat.zero_lt_succ 15) (fun _ _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)

#print axioms checked
end Lachesis.FA4Clc.Proof
