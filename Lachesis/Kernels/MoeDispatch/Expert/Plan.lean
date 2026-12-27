import Kernels.MoeDispatch.Prepare.Plan

/-! # The stand-in client

Thread number v reads dispatched vector v if present, then copies vector v
of the supplied expert output into the return area or the staging tensor.
-/

namespace Lachesis.Dispatch.Expert
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def receive (κ : Fin S.launches.length) (r i c m v : Nat) (u : Told) : Actions :=
  if v < 8*m*widths.sum/16 then
    [(i+8,scalar (S := S) κ 0 8),
     (i+10,readVec (heapVec κ.val r (At.payload c+16*v) 4 4) .weak u)]
  else []

def after (i m v : Nat) := if v < 8*m*widths.sum/16 then i+11 else i+8

def send (κ : Fin S.launches.length) (r j c v : Nat) (direct : Bool) (y : VectorRead) : Actions :=
  [(j,scalar (S := S) κ 2 8),
   (j+1,scalar (S := S) κ 3 8),
   (j+4,readVec (heapVec κ.val 8 (16*v) 4 4) .weak y.told),
   (j+5,writeVec (heapVec κ.val (if direct then r else 9)
      (if direct then At.contributions c+16*v else 16*v) 4 4) .weak 4
     [y.get 0,y.get 1,y.get 2,y.get 3])]

def actions (κ : Fin S.launches.length) (r c m v : Nat) (direct first : Bool)
    (u : Told) (y : VectorRead) : Actions :=
  let i := entry κ.val
  let j := after i m v
  admission κ.val ++ trigger i first ++ [(i+5,scalar (S := S) κ 1 4)] ++
    receive (S := S) κ r i c m v u ++ send (S := S) κ r j c v direct y ++
    [(j+6,⟨[[.exit]],[]⟩)]

structure Plan (P : H.Prefix t (fun _ => True)) (r m v : Nat) (direct : Bool) where
  first : Bool
  received : Told
  y : VectorRead
  walk : P.toTrack.Walk 0 (after (entry t.1.val) m v + 7) (S.prog.env t).code.length 0 []
    (actions (S := S) t.1 r C.capacity m v direct first received y)

end Lachesis.Dispatch.Expert
