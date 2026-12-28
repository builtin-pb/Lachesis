import Kernels.FA4SplitContext.CorrScatter
import Kernels.FA4SplitContext.CorrWrite4
import Kernels.FA4SplitContext.CorrMultiply
import Kernels.FA4SplitContext.CorrTensorLane

/-! # What is put in the epilogue's local tile
Each of the sixteen tensor loads of a row supplies two vector stores.
An approximation may select any of the reciprocals allowed by PTX. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Lachesis.Float (f32)

structure Final where
  total : Nat
  ref : Nat
  accum : Nat → Nat → Nat
  fit : total < 2^32
  bound : ref < 2^32
  small : ∀ j < 16, ∀ i < 8, accum j i < 2^32

def Final.nz (F : Final) :=
  (AluOp.fsetp ⟨true,false,true,false⟩ f32 false 1).apply [F.total,0]

def Final.divisor (F : Final) := AluOp.selp.apply [F.total,1065353216,F.nz]

def Final.recip (F : Final) (y : Nat) := Float.Holds .rcp true [F.divisor] y

def Final.chunk (F : Final) (j d : Nat) (ys : List Nat) : Prop :=
  ∃ y z w, F.recip y ∧ product (F.accum j) y (2*d) z ∧
    product (F.accum j) y (2*d+1) w ∧ ys = unpack z ++ unpack w

def vecPC (u : Nat) : Nat → Nat
  | 0 => 4055+609*u
  | 1 => 4089+609*u
  | 2 => 4117+609*u
  | 3 => 4145+609*u
  | j => 4170+609*u+23*(j-4)

def writePC (u j d : Nat) :=
  vecPC u j + match j with
  | 0 => 19+7*d
  | 1 | 2 => 16+4*d
  | 3 => 13+4*d
  | 15 => (if u=0 then 13 else 11)+3*d
  | _ => 12+3*d

def cellStart (u j : Nat) := 128+128*u+8*j

def transfer (e : Env Reg (Option Nat × Loc)) (x tid u j : Nat) (F : Final) :=
  let a := cellStart u j
  [tcRead e (vecPC u j) (tensorAddr tid a) (rowCells x tid a 8) (F.accum j),
   write4 (writePC u j 0) (vec x u (tid%128) (2*j)) (F.chunk j 0),
   write4 (writePC u j 1) (vec x u (tid%128) (2*j+1)) (F.chunk j 1)]

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {pc m n : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs} {F : Final}
  {u y z w : Nat} (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
theorem emit {r : Reg} {xs : List (Src Reg)} (hu : u < 2) (recip : F.recip y)
    (j d : Nat) (bound : 2*j+d < 32)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.st .weak (.sp .shared) 4
      (.disp r 32 ↑(16384*((2*j+d)/8) : Nat)) xs))
    (len : xs.length = 4)
    (dst : b.lookup r = some (atVec u t.2.2.val ((2*j+d)%8)))
    (left : product (F.accum j) y (2*d) z) (right : product (F.accum j) y (2*d+1) w)
    (values : vals 0 b xs = some (unpack z ++ unpack w))
    (next : Walk (S.prog.env t) n (pc+1) m b tail) :
    Walk (S.prog.env t) (n+1) pc m b
      (write4 pc (vec t.2.1.val u (t.2.2.val%128) (2*j+d)) (F.chunk j d) :: tail) := by
  refine put4 (Tile.text H ht) hp hc len ?_
    (store_vec H ht hu (Nat.mod_lt _ (by decide)) bound) values
    ⟨y,z,w,recip,left,right,rfl⟩ next
  rw [opd,dst]
  exact congrArg some (plane (tid:=t.2.2.val) hu bound)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.emit
