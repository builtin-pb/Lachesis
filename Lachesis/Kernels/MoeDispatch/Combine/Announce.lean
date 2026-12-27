import Proofs.Kit.Flow.Arith
import Kernels.MoeDispatch.Spin
import Kernels.MoeDispatch.Launch.Scalar
import Kernels.MoeDispatch.Entry
import Kernels.MoeDispatch.Launch.Address

/-! # Notification and arrival at the first CTA barrier

Only the first warp reads phase. Within that warp, lanes zero through
seven each wait for one rank, after sending to that rank in block zero. -/

namespace Lachesis.Dispatch
open Front

namespace Site
abbrev combineGrid := 16
abbrev combineSpin := 48
abbrev combineBar := 54
abbrev combineVote := 72
abbrev combineRows := 102
abbrev combineTrigger := 1355
abbrev combineExit := 1356
end Site

namespace Combine
variable {S : Launches}

noncomputable def param (p : Nat) := combineText.program.params.getD p default

noncomputable def field (κ : Fin S.launches.length) (o v : Nat) : Record :=
  argumentRead (S:=S) κ (param 0) o 8 (.num v)

def grid (κ : Fin S.launches.length) (i : Nat) : Actions :=
  [(i+1,scalar (S:=S) κ 2 4),(i+2,scalar (S:=S) κ 3 4),(i+3,scalar (S:=S) κ 4 4),
   (i+4,scalar (S:=S) κ 5 4),(i+5,scalar (S:=S) κ 6 4),
   (i+13,⟨[[.asyncWait .grid]],[]⟩)]

def pollStart (x u i : Nat) := if x = 0 ∧ u < 8 then i+23 else i+10

def acquireAt (x u i : Nat) := pollStart x u i + (if u < 8 then 12 else 2)

def barAt (x u i : Nat) := if u < 32 then acquireAt x u i + 2 else i+4

noncomputable def phaseRead (κ : Fin S.launches.length) (C : Calls) (r i : Nat) (f : Told) : Actions :=
  [(i+3,field (S:=S) κ 4104 (C.buffer r r)),
   (i+5,readVec (heapVec κ.val r 0 4 1) .weak f)]

noncomputable def signal (κ : Fin S.launches.length) (C : Calls) (r u i z : Nat) : Actions :=
  [(i+15,field (S:=S) κ (2056+8*u) (C.buffer r u + At.combine C.capacity 0)),
   (i+17,⟨[[.fence .aliased]],[]⟩),
   (i+18,writeVec (heapVec κ.val u (At.combine C.capacity r) 4 1) (.strong .release .sys) 4 [z])]

noncomputable def poll (κ : Fin S.launches.length) (C : Calls) (r u i z : Nat) (s : Told) : Actions :=
  [(i+4,field (S:=S) κ (2056+8*r) (C.buffer r r + At.combine C.capacity 0)),
   (i+8,spin (heapBytes κ.val r (At.combine C.capacity u) 4) z s)]

noncomputable def announce (κ : Fin S.launches.length) (C : Calls)
    (r x u i : Nat) (f : Told) (c : Pick) (s : Told) : Actions :=
  if u < 32 then
    let z := reply f c 0
    phaseRead (S:=S) κ C r i f ++
      (if x = 0 ∧ u < 8 then signal (S:=S) κ C r u i z else []) ++
      (if u < 8 then poll (S:=S) κ C r u (pollStart x u i) z s else []) ++
      [(acquireAt x u i,⟨[[.fence (.thread .acquire .sys)]],[]⟩)]
  else []

def atBar (n x u : Nat) : Flow.Regs :=
  [(41,Flow.ind (n = 0)),(2,256),(4,7168),(8,rowBytes),(9,262144),(10,x),(11,14336),(15,u)]

variable {C : Calls} {H : History S C} {t : S.Thread} {allow : Record → Prop}

structure Prelude (P : H.Prefix t allow) (r n x u : Nat) where
  f : Told
  c : Pick
  s : Told
  front : P.toTrack.Walk 0 (barAt x u (entry t.1.val+14)) Site.combineBar 0 (atBar n x u)
    (admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C r x u (entry t.1.val+14) f c s)

end Combine
end Lachesis.Dispatch
