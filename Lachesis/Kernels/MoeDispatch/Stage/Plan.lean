import Kernels.MoeDispatch.Prepare.Plan

/-! # Returning rows and triggering combine

The first seven warps copy four vectors per lane in a staged block.
Even a block with no row to copy joins before the leader signals.
Direct calls reach the same signal without that barrier.
-/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

abbrev Site.stageGrid := 14
abbrev Site.stageBarrier := 317

namespace Stage
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def beginGrid (κ : Fin S.launches.length) (r i : Nat) (phase : VectorRead) : Actions :=
  [(i,scalar (S := S) κ 0 8),
   (i+1,scalar (S := S) κ 1 8),
   (i+2,scalar (S := S) κ 2 4),
   (i+3,scalar (S := S) κ 3 4),
   (i+4,scalar (S := S) κ 4 4),
   (i+5,scalar (S := S) κ 5 8),
   (i+6,scalar (S := S) κ 6 8),
   (i+7,scalar (S := S) κ 7 4),
   (i+8,scalar (S := S) κ 8 4),
   (i+9,scalar (S := S) κ 9 4),
   (i+10,scalar (S := S) κ 10 4),
   (i+11,scalar (S := S) κ 11 8),
   (i+12,scalar (S := S) κ 12 4),
   (i+Site.stageGrid,⟨[[.asyncWait .grid]],[]⟩),
   (i+15,readVec (heapVec κ.val r 0 4 1) .weak phase.told)]

def test (k r i m x : Nat) (phase count : VectorRead) : Actions :=
  [(i+33,readVec (heapVec k r (At.received (bank (phase.get 0)) (x/m)) 4 1) .weak count.told)]

def copies (k r c i x u : Nat) (vs : Nat → VectorRead) : Actions :=
  let off := fun a => x*rowBytes + 16*u + 3584*a
  ((List.range 4).map fun a => (i+60+a,readVec (heapVec k 8 (off a) 4 4) .weak (vs a).told)) ++
    ((List.range 4).map fun a => (i+65+a,writeVec (heapVec k r (At.contributions c + off a) 4 4)
      .weak 4 [(vs a).get 0,(vs a).get 1,(vs a).get 2,(vs a).get 3]))

abbrev used (x m : Nat) (count : VectorRead) := toInt 32 (x%m) < toInt 32 (count.get 0)

def joinAt (i x u m : Nat) (count : VectorRead) :=
  if used x m count then if u < 224 then i+72 else i+58 else i+36

def tailAt (i x u m : Nat) (direct : Bool) (count : VectorRead) :=
  if direct then i+25 else joinAt i x u m count+1

def signal (j u : Nat) (first : Bool) : Actions :=
  if u = 0 then [(j+3,⟨[[.fence (.thread .release .gpu)]],[]⟩)] ++ trigger (j+4) first else []

def last (j u : Nat) := if u = 0 then j+5 else j+3

def actions (t : S.Thread) (r c m x u : Nat) (direct first : Bool)
    (phase count : VectorRead) (vs : Nat → VectorRead) (meeting : Told) : Actions :=
  let k := t.1.val
  let i := entry k
  let j := tailAt i x u m direct count
  admission k ++ beginGrid (S := S) t.1 r i phase ++
    (if direct then [] else test k r i m x phase count ++
      (if used x m count ∧ u < 224 then copies k r c i x u vs else []) ++
      [(joinAt i x u m count,barrier (S := S) t 0 Site.stageBarrier meeting)]) ++
    signal j u first ++ [(last j u,⟨[[.exit]],[]⟩)]

structure Plan (P : H.Prefix t (fun _ => True)) (r m x u : Nat) (direct : Bool) where
  first : Bool
  phase : VectorRead
  count : VectorRead
  vs : Nat → VectorRead
  meeting : Told
  walk : P.toTrack.Walk 0 (last (tailAt (entry t.1.val) x u m direct count) u+1)
    (S.prog.env t).code.length (if direct then 0 else 1) []
    (actions (S := S) t r C.capacity m x u direct first phase count vs meeting)

end Stage
end Lachesis.Dispatch
