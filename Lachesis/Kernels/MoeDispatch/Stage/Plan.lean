import Kernels.MoeDispatch.Prepare.Plan

/-! # Stage advances phase and optionally copies the returned rows

A whole block handles one staged row. Its first 128 lanes copy four
vectors each, the others three. The direct path needs only the common
phase update.
-/

namespace Lachesis.Dispatch
open Front Lachesis.Flow

abbrev Site.stageGrid := 13

namespace Stage
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def beginGrid (κ : Fin S.launches.length) (r i : Nat) (first : Bool) (phase : VectorRead) : Actions :=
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
   (i+Site.stageGrid,⟨[[.asyncWait .grid]],[]⟩)] ++ trigger (i+14) first ++
   [(i+15,readVec (heapVec κ.val r 0 4 1) (.strong .relaxed .gpu) phase.told)]

def update (k r i x u : Nat) (phase : VectorRead) : Actions :=
  if x = 0 ∧ u = 0 then
    [(i+26,writeVec (heapVec k r 0 4 1) (.strong .relaxed .gpu) 4 [(phase.get 0+1)%2^32])]
  else []

def after (i x u : Nat) := if x = 0 ∧ u = 0 then i+29 else i+27

def test (k r j m x : Nat) (phase count : VectorRead) : Actions :=
  [(j+10,readVec (heapVec k r (At.received (bank (phase.get 0)) (x/m)) 4 1) .weak count.told)]

def readAt (j u a : Nat) := if u < 128 then j+51+6*a else j+53+9*a

def copy (k r c j x u a : Nat) (v : VectorRead) : Actions :=
  let off := x*rowBytes + 16*u + 4096*a
  let z := readAt j u a
  [(z,readVec (heapVec k 8 off 4 4) .weak v.told),
   (z+2,writeVec (heapVec k r (At.contributions c + off) 4 4) .weak 4
     [v.get 0,v.get 1,v.get 2,v.get 3])]

def copies (k r c j x u : Nat) (vs : Nat → VectorRead) : Actions :=
  (List.range (if u < 128 then 4 else 3)).flatMap fun a => copy k r c j x u a (vs a)

abbrev used (x m : Nat) (count : VectorRead) := toInt 32 (x%m) < toInt 32 (count.get 0)

def last (j x u m : Nat) (direct : Bool) (count : VectorRead) :=
  if direct then j else if used x m count then if u < 128 then j+76 else j+81 else j+13

def actions (κ : Fin S.launches.length) (r c m x u : Nat) (direct first : Bool)
    (phase count : VectorRead) (vs : Nat → VectorRead) : Actions :=
  let k := κ.val
  let i := entry k
  let j := after i x u
  admission k ++ beginGrid (S := S) κ r i first phase ++ update k r i x u phase ++
    (if direct then [] else test k r j m x phase count ++
      if used x m count then copies k r c j x u vs else []) ++
    [(last j x u m direct count,⟨[[.exit]],[]⟩)]

structure Plan (P : H.Prefix t (fun _ => True)) (r m x u : Nat) (direct : Bool) where
  first : Bool
  phase : VectorRead
  count : VectorRead
  vs : Nat → VectorRead
  walk : P.toTrack.Walk 0 (last (after (entry t.1.val) x u) x u m direct count+1)
    (S.prog.env t).code.length 0 []
    (actions (S := S) t.1 r C.capacity m x u direct first phase count vs)

end Stage
end Lachesis.Dispatch
