import Kernels.FA4SplitContext.SoftSteps
import Kernels.FA4SplitContext.SoftEdges

/-! # From the bounds of a nonempty ticket to the mailbox

Each key block consumes ten warp meetings. The last named arrival
follows both shared stores. No extra iteration is run for a singleton.
-/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 700000
open Front Flow Prepare Partial
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i j k rem top sum : Nat} {B : Block c} {D : Transcript}
  {tail : List (Entry Location)}

def more (f : Launched) (t : S.Thread) (D : Transcript) (i k : Nat) : Nat → Nat → List (Entry Location)
  | _, 0 => []
  | j, rem+1 => moreBlock f t D i k j ++ more f t D i k (j+1) rem

def blocks (f : Launched) (t : S.Thread) (B : Block c) (D : Transcript) (i k : Nat) :=
  openBlock f t D i k ++ more f t D i k 0 (size B-1) ++ report t B D

variable (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
include H ht hw

theorem run (count : j+1+rem=size B) (ok : top < 2^32) (fit : sum < 2^32)
    (done : D.done factor (high c B.b B.s) (c.nk B.b) j top sum)
    (next : Walk (S.prog.env t) n 3308 (m+10*rem+1) (leave c t.2.2.val i (k+size B)) tail) :
    Walk (S.prog.env t) (n+3+340*rem) (edge rem) m (after B t.2.2.val i k j top sum rem)
      (more f t D i k j rem ++ (report t B D ++ tail)) := by
  induction rem generalizing j top sum m with
  | zero =>
    have h : D.done factor (high c B.b B.s) (c.nk B.b) (size B-1) top sum := by
      rwa [show size B-1=j by omega]
    change Walk _ (n+3) 3305 m (exit c t.2.2.val i (k+j+1) top sum) (report t B D ++ tail)
    rw [show k+j+1=k+size B by omega]
    exact finish H ht hw ok fit h next
  | succ rem ih =>
    rw [more,List.append_assoc,show n+3+340*(rem+1)=n+3+340*rem+6+334 by omega]
    refine more_step H ht hw ok done fun peak total lt small good => ?_
    have cnt : j+2+rem = size B := by omega
    refine back_edge (Tile.text H ht) H.contract cnt ?_
    exact ih cnt lt small good (by rw [show m+10+10*rem+1=m+10*(rem+1)+1 by omega]; exact next)

theorem process
    (next : Walk (S.prog.env t) n 3308 (m+10*size B+1) (leave c t.2.2.val i (k+size B)) tail) :
    Walk (S.prog.env t) (n+3+340*(size B-1)+562) 2403 m (ticketBank B t.2.2.val i k)
      (blocks f t B D i k ++ tail) := by
  have len := extent B H.contract
  have count : 1+(size B-1)=size B := by omega
  simp only [blocks,List.append_assoc]
  refine open_step H ht hw fun peak total lt small done => ?_
  refine first_edge (Tile.text H ht) H.contract count ?_
  refine run H ht hw count lt small done ?_
  rw [show m+10+10*(size B-1)+1=m+10*size B+1 by omega]
  exact next

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.process
