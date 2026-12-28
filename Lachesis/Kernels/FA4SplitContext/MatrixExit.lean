import Kernels.FA4SplitContext.MatrixAgree

/-! # Relinquish the permit, synchronize 416 threads, free the entire tile and exit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

def relinquish (e : Env Reg Location) (x : Nat) : Stages := fun _ u _ =>
  some (if e.leads then
    [[.acc ⟨[(some 1,.alloc x 1)], .rmw .weak (.relinquish 0) none (u.own 2)⟩]] else [])

def free (e : Env Reg Location) (x : Nat) : Stages := fun _ u _ =>
  some (if e.leads then
    [[.acc ⟨[(some 1,.alloc x 1)], .rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
      .acc ⟨cells x 0 512, .rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]] else [])

def close (e : Env Reg Location) (x : Nat) :=
  [collective e 2159 0 (relinquish e x),named e 2160 2 416 true,
   collective e 2162 (Nat.pair 512 0) (free e x),leave]

variable {e : Env Reg Location} {n m x : Nat}
  (text : OfText e forward.line 5309 0) (d : Device e x)
  (alloc : e.alloc = some (some 1,.alloc x 1))

include text d alloc in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem finish (peers : e.peers full = 32) :
    Walk e (n+11) 2159 m [(1170,0),(43,12)] (close e x) := by
  have side : e.side = 0 := by unfold Env.side; rw [d.single]; rfl
  refine agree text rfl rfl rfl (fun _ => ⟨_,rfl⟩) ?_ ?_
  · intro s hs u v
    simp only [Instr.step,alloc,side,tcStep,Env.peerWait,d.single,Option.isSome_none,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,relinquish]
    cases e.leads <;> rfl
  refine syncNamed text peers 2 416 true rfl rfl rfl (by decide) ?_
  refine Go.alu (w:=512) text rfl rfl rfl rfl rfl rfl ?_
  refine agree text rfl rfl rfl (fun _ => ⟨_,rfl⟩) ?_ ?_
  · intro s hs u v
    have h0 : opd 0 [(1662,512),(1170,0),(43,12)] (.reg 1170) = some 0 := rfl
    have h1 : opd 0 [(1662,512),(1170,0),(43,12)] (.reg 1662) = some 512 := rfl
    simp only [Instr.step,alloc,side,tcStep,Env.peerWait,d.single,Option.isSome_none,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,hs.kn.opd text h0,hs.kn.opd text h1,
      show nUnits 512 = some 16 from rfl,show unitCols * 16 = 512 from rfl,
      show tmemLanes = 128 from rfl,d.tile 0 512 (by decide),
      Option.bind_eq_bind,Option.bind_some,free]
    cases e.leads <;> rfl
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (w:=12) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Tile.exit text

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.finish
