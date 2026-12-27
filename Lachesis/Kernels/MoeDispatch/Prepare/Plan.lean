import Kernels.MoeDispatch.Launch.Scalar
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Launch.Dims
import Kernels.MoeDispatch.Launch.Bank
import Kernels.MoeDispatch.Meeting
import Kernels.MoeDispatch.Sites
import Kernels.AllReduce.Push.Turn

/-! # Prepare's two sides of the CTA barrier

The first thread increments phase and clears done. All eight threads read
phase after the meeting and clear one send count and one receive count.
-/

namespace Lachesis.Dispatch
open Front Lachesis.Flow
export AllReduce (VectorRead positive32 wideSigned)

abbrev Site.prepareGrid := 6
abbrev Site.prepareBarrier := 20

namespace Prepare
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def beginGrid (κ : Fin S.launches.length) (i : Nat) (first : Bool) : Actions :=
  [(i,scalar (S := S) κ 0 8),
   (i+1,scalar (S := S) κ 1 8),
   (i+2,scalar (S := S) κ 2 8),
   (i+3,scalar (S := S) κ 3 4),
   (i+4,scalar (S := S) κ 4 8),
   (i+Site.prepareGrid,⟨[[.asyncWait .grid]],[]⟩)] ++ trigger (i+7) first

def update (k r i u : Nat) (prev : VectorRead) : Actions :=
  if u = 0 then
    [(i+15,readVec (heapVec k r 0 4 1) .weak prev.told),
     (i+17,writeVec (heapVec k r 0 4 1) .weak 4 [(prev.get 0+1)%2^32]),
     (i+19,writeVec (heapVec k r At.done 4 1) .weak 4 [0])]
  else []

def joinAt (i u : Nat) := if u = 0 then i+Site.prepareBarrier else i+14

def clear (k r j u : Nat) (phase : VectorRead) : Actions :=
  [(j+7,writeVec (heapVec k r (At.sent u) 4 1) .weak 4 [0]),
   (j+8,readVec (heapVec k r 0 4 1) .weak phase.told),
   (j+18,writeVec (heapVec k r (At.received (1-bank (phase.get 0)) u) 4 1) .weak 4 [2^32-1])]

def actions (t : S.Thread) (r u : Nat) (first : Bool) (prev phase : VectorRead) (meeting : Told) : Actions :=
  let k := t.1.val
  let i := entry k
  let j := joinAt i u
  admission k ++ beginGrid (S := S) t.1 i first ++ update k r i u prev ++
    [(j,barrier (S := S) t 0 Site.prepareBarrier meeting)] ++ clear k r j u phase ++
    [(j+19,⟨[[.exit]],[]⟩)]

structure Plan (P : H.Prefix t (fun _ => True)) (r u : Nat) where
  first : Bool
  prev : VectorRead
  phase : VectorRead
  meeting : Told
  walk : P.toTrack.Walk 0 (joinAt (entry t.1.val) u+20) (S.prog.env t).code.length 1 []
    (actions (S := S) t r u first prev phase meeting)

end Prepare
end Lachesis.Dispatch
