import Kernels.SparseAttention.RotaryCopy
import Kernels.SparseAttention.CancelReaders
import Kernels.SparseAttention.PrologueDefs

/-! # Rotary lanes' loop heads

The lane is numbered from zero at thread 320. Register 3245 points
128 bytes past its first index. Register 3242 counts up to zero. -/

namespace Lachesis.SparseAttention
open Front Flow

namespace Rotary

def base (k : KLaunch) (l : Nat) : Regs :=
  [(3205,Arr.len.addr k), (3206,2048), (3208,2048), (3209,l/8),
   (3210,Arr.kv.addr k), (3211,576), (3212,8*(l%8)), (3213,pool k),
   (3218,adr (offset l 0)), (3219,adr (offset l 1)),
   (3220,adr (offset l 2)), (3221,adr (offset l 3)),
   (3222,adr (offset l 4)), (3223,adr (offset l 5)),
   (3224,adr (offset l 6)), (3225,adr (offset l 7)),
   (3226,Arr.ids.addr k + 128)]

def row (k : KLaunch) (l r p i : Nat) : Regs :=
  (3227,p%2)::(3204,r)::(3228,i)::base k l

def cursor (k : KLaunch) (r l t : Nat) :=
  Arr.ids.addr k + 4*(2048*r + index t l 0) + 128

def loop (k : KLaunch) (l r p i t : Nat) : Regs :=
  (3246,t)::(3245,cursor k r l t)::(3242,2^32-(tiles k r-t))::(3241,p%2)::
    row k l r p (i+t)

def loaded (k : KLaunch) (l r p i t : Nat) : Regs :=
  let a := fun g => slot k r (index t l g)
  [(3249,a 0),(3251,a 1),(3253,a 2),(3255,a 3),
   (3256,a 4),(3258,a 5),(3260,a 6),(3262,a 7)] ++ loop k l r p i t

end Rotary

namespace Tree

def rotarySlots (k : KLaunch) (r l t : Nat) (q : Tree) : Tree :=
  (List.range 8).foldr (fun g => slots k r (Rotary.index t l g) 1) q

def rotaryCopies (k : KLaunch) (c r l t : Nat) (q : Tree) : Tree :=
  (List.range 8).foldr (fun g => rotaryCopy k c l g (slot k r (Rotary.index t l g))) q

def rotaryTile (k : KLaunch) (c r l p i t : Nat) (q : Tree) : Tree :=
  rotarySlots k r l t <| wait c 229456 (i+t) <|
    (if t = 0 then wait c 229424 (p+1) else id) <|
      fence (.proxy (.sp .shared)) <| rotaryCopies k c r l t <| rotaryArrive c (i+t) l q

end Tree
end Lachesis.SparseAttention
