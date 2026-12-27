import Kernels.MoeDispatch.Prepare.Plan

/-! # Sanitize writes only unused expert-ID rows

The grid rounds up. A tail thread exits before reading phase. Each other
thread tests its ticket against the count that was sent for this sender.
-/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

abbrev Site.sanitizeGrid := 20

namespace Sanitize
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def args (κ : Fin S.launches.length) (i : Nat) : Actions :=
  [(i,scalar (S := S) κ 0 8),
   (i+1,scalar (S := S) κ 1 8),
   (i+2,scalar (S := S) κ 2 8),
   (i+3,scalar (S := S) κ 3 4),
   (i+4,scalar (S := S) κ 4 4),
   (i+5,scalar (S := S) κ 5 4),
   (i+6,scalar (S := S) κ 6 4)]

def test (k r i m row : Nat) (first : Bool) (phase count : VectorRead) : Actions :=
  [(i+Site.sanitizeGrid,⟨[[.asyncWait .grid]],[]⟩)] ++ trigger (i+21) first ++
    [(i+22,readVec (heapVec k r 0 4 1) .weak phase.told),
     (i+30,readVec (heapVec k r (At.received (bank (phase.get 0)) (row/m)) 4 1) .weak count.told)]

def clear (k r i c m row : Nat) : Actions :=
  let off := At.array c m 2 + 32*row
  let ones := [2^32-1,2^32-1,2^32-1,2^32-1]
  [(i+57,writeVec (heapVec k r off 4 4) .weak 4 ones),
   (i+58,writeVec (heapVec k r (off+16) 4 4) .weak 4 ones)]

abbrev used (row m : Nat) (count : VectorRead) := toInt 32 (row%m) < toInt 32 (count.get 0)

def last (i row m : Nat) (count : VectorRead) :=
  if row < 8*m then if used row m count then i+33 else i+63 else i+15

def actions (κ : Fin S.launches.length) (r c m row : Nat) (first : Bool) (phase count : VectorRead) : Actions :=
  let k := κ.val
  let i := entry k
  admission k ++ args (S := S) κ i ++
    (if row < 8*m then test k r i m row first phase count ++
      if used row m count then [] else clear k r i c m row else []) ++
    [(last i row m count,⟨[[.exit]],[]⟩)]

structure Plan (P : H.Prefix t (fun _ => True)) (r m row : Nat) where
  first : Bool
  phase : VectorRead
  count : VectorRead
  walk : P.toTrack.Walk 0 (last (entry t.1.val) row m count+1) (S.prog.env t).code.length 0 []
    (actions (S := S) t.1 r C.capacity m row first phase count)

end Sanitize
end Lachesis.Dispatch
