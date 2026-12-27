import Kernels.AllReduce.Norm.LoadShape
import Kernels.AllReduce.CountControl
import Kernels.AllReduce.Meet.Sites

/-! # The twelve full-warp meetings in a norm

One encounter for barrier 1, a butterfly sum, one encounter for barrier 0, and the butterfly sum over the warp results. The issued record distinguishes a missing operand from a disagreement about the instruction. -/

namespace Lachesis.AllReduce.Norm
open Front

variable {S : Launches}

def rendezvous (t : S.Thread) (m x : Nat) (u : Told) : List (List (Ev Location)) :=
  let l := (S.prog.env t).meet full m
  [[.meet l ⟨Meet.site (t.2.2.val/32) m,x⟩ u.ins,
    .acc ⟨[l],.rmw .weak .rendezvousArrive none (u.own 0)⟩],
   [.acc ⟨[l],.read .weak (.wait (.reached 32)) (u.own 1)⟩]]

def barrier (t : S.Thread) (m : Nat) (u : Told) : Record :=
  let b : Fin 16 := if m=0 then 1 else 0
  let wait := m != 0 || t.2.2.val < 32
  ⟨rendezvous (S := S) t m b.val u ++
    barEvs ((S.prog.env t).bar b) ((if m=0 then 896 else 0),none) 0 896 1 wait
      (u.own 2) (u.own 3),[]⟩

def arrivals (t : S.Thread) (i : Nat) (u : Told) (v : Val) : Actions :=
  [(i+48,barrier (S := S) t 0 u)] ++
    if t.2.2.val = 0 then [(i+52,countAdd t.1.val v)] else []

def afterArrival (tid i : Nat) : Nat :=
  if tid < 32 then (if tid=0 then i+54 else i+51) else i+49

def source (tid b : Nat) : Fin 32 :=
  ⟨(shflSrc .bfly (tid%32) b 31).1 % 32,Nat.mod_lt _ (by decide)⟩

def exchange (t : S.Thread) (m b x : Nat) (u : Told) : Record :=
  let a : Record := ⟨rendezvous (S := S) t m (x%2^32) u,[]⟩
  if (u.ins (source t.2.2.val b)).isSome then a else a.fail

def Operand (tid b y : Nat) (u : Told) : Prop :=
  ∀ o, u.ins (source tid b) = some o → y = o.arg

def shuffle (t : S.Thread) (i m a b : Nat) (R : Nat → Nat) (u : Nat → Told) : Actions :=
  [(i,exchange (S := S) t m 16 (R a) (u 0)),
   (i+2,exchange (S := S) t (m+1) 8 (R (b+2)) (u 1)),
   (i+4,exchange (S := S) t (m+2) 4 (R (b+5)) (u 2)),
   (i+6,exchange (S := S) t (m+3) 2 (R (b+8)) (u 3)),
   (i+8,exchange (S := S) t (m+4) 1 (R (b+11)) (u 4))]

structure Inputs (tid b : Nat) (R : Nat → Nat) (u : Nat → Told) : Prop where
  at16 : Operand tid 16 (R b) (u 0)
  at8 : Operand tid 8 (R (b+3)) (u 1)
  at4 : Operand tid 4 (R (b+6)) (u 2)
  at2 : Operand tid 2 (R (b+9)) (u 3)
  at1 : Operand tid 1 (R (b+12)) (u 4)

def subtotal (t : S.Thread) (x : Nat) : Record :=
  writeVec (sharedVec t.1.val t.2.1.val warpName (4*(t.2.2.val/32)) 4 1) .weak 4 [x]

def fetched (t : S.Thread) (v : VectorRead) : Record :=
  readVec (sharedVec t.1.val t.2.1.val warpName (4*(t.2.2.val%32)) 4 1) .weak v.told

def atSync (tid i : Nat) : Nat := if tid%32=0 then i+6 else i+2

def sharing (t : S.Thread) (i x : Nat) : Actions :=
  if t.2.2.val%32=0 then [(i+5,subtotal (S := S) t x)] else []

def afterSync (tid i : Nat) : Nat := if tid%32 < 28 then i+9 else i+5

def reading (t : S.Thread) (i : Nat) (v : VectorRead) : Actions :=
  if t.2.2.val%32 < 28 then [(i+8,fetched (S := S) t v)] else []

def warp (t : S.Thread) (i : Nat) (R : Nat → Nat) (a b : Nat → Told) (c : Told) (v : VectorRead) : Actions :=
  let j := atSync t.2.2.val (i+15)
  [(i,⟨[[.asyncWait (.group false 0)]],[]⟩)] ++ shuffle (S := S) t (i+5) 1 95 280 R a ++
    sharing (S := S) t (i+15) (R 294) ++ [(j,barrier (S := S) t 6 c)] ++
    reading (S := S) t j v ++ shuffle (S := S) t (afterSync t.2.2.val j) 7 301 305 R b

def afterWarp (tid i : Nat) : Nat := afterSync tid (atSync tid (i+15)) + 10

end Lachesis.AllReduce.Norm
