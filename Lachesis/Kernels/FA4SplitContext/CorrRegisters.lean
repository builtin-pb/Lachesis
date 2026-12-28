import Kernels.FA4SplitContext.CorrFinal
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4SplitContext.CorrSlab

/-! # Live registers for the sixteen repeated tensor loads
All offsets after the first plane reuse that plane's eight addresses. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def tidKey (u : Nat) := 3191+1467*u
def carry (u tid keys q pre : Nat) (b : Regs) : Regs :=
  [(tidKey u,tid),(37,1024),(3163,keys),(3101,q),(3157,pre)] ++ b

def guardKey (u : Nat) : Nat → Nat
  | 0 => 4018+644*u
  | 1 => 4037+655*u
  | 2 => 4075+655*u
  | 3 => 4107+655*u
  | 4 => 4139+655*u
  | j => 4168+655*u+27*(j-5)

def points (tid u j : Nat) : Regs :=
  let p := 655*u
  let addrs (i : Nat) := atVec u tid i
  let first := [(4044+p,addrs 0),(4052+p,addrs 1),(4051+p,bump tid 1)]
  let second := [(4079+p,addrs 2),(4084+p,addrs 3),(4078+p,bump tid 2)]
  let third := [(4111+p,addrs 4),(4116+p,addrs 5)]
  let fourth := [(4140+p,addrs 6),(4145+p,addrs 7)]
  match j with
  | 0 => []
  | 1 => first
  | 2 => first ++ second
  | 3 => first ++ second ++ third
  | _ => first ++ second ++ third ++ fourth

def dstKey (u j d : Nat) :=
  655*u + match j%4 with
  | 0 => 4044+8*d
  | 1 => 4079+5*d
  | 2 => 4111+5*d
  | _ => 4140+5*d

def srcKeys (u j d : Nat) : List (Src Reg) :=
  let x := 655*u + match j with
    | 1 => 4080+5*d
    | 2 => 4112+5*d
    | _ => 4169+27*(j-4)+4*d
  [.reg x,.reg (x+1),.reg (x+2),.reg (x+3)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1900000 in
theorem vec_op {u j d : Nat} (hu : u < 2) (piece : j=1 ∨ j=2 ∨ (4 ≤ j ∧ j<15)) (hd : d < 2) :
    forward.line (writePC u j d) = (none,.st .weak (.sp .shared) 4
      (.disp (dstKey u j d) 32 ↑(16384*((2*j+d)/8) : Nat)) (srcKeys u j d)) := by
  rcases piece with rfl | rfl | ⟨lo,hi⟩
  · interval_cases u <;> interval_cases d <;> rfl
  · interval_cases u <;> interval_cases d <;> rfl
  interval_cases u <;> interval_cases d <;> interval_cases j <;> rfl

def work (tid u j y : Nat) : Regs :=
  [(guardKey u j,0),(4019+654*u,pair y y),(4010+651*u,tensorAddr tid 128)] ++ points tid u j

def late (u q pre : Nat) : Regs :=
  if u=0 then [(4465,(AluOp.cvt 64 32 true).apply [pre]),(4466,(AluOp.cvt 64 32 true).apply [q])] else []

def onDeck (u j : Nat) := if j=0 then 4049+608*u else vecPC u j - 7
def done (u : Nat) := 4440+607*u
def cut (u : Nat) := 4000+659*u

theorem carry_low {u tid keys q pre : Nat} {b : Regs} (stage : u=0 ∨ u=1)
    (low : Below (cut u) b) : Below (cut u) (carry u tid keys q pre b) := by
  apply below low
  rcases stage with rfl|rfl <;> rfl

theorem present_key {keys : Nat} (present : 0 < keys ∧ keys ≤ 65536) :
    (AluOp.setp .eq 32 false).apply [keys,0] = 0 := by
  rw [a_eq,ind_zero (by omega)]

theorem cell_bound {u j : Nat} (hu : u < 2) (hj : j < 16) : cellStart u j + 8 ≤ 512 := by
  unfold cellStart
  omega

theorem cell_addr {u tid j : Nat} (hu : u < 2) (hj : j < 16) :
    (AluOp.add 32).apply [tensorAddr tid 128,128*u+8*j] = tensorAddr tid (cellStart u j) := by
  have lim := cell_bound hu hj
  rw [a_add,show tensorAddr tid 128 + (128*u+8*j) = tensorAddr tid (cellStart u j) by
    unfold tensorAddr cellStart; omega,Nat.mod_eq_of_lt (addr_fits (by omega))]

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.cell_addr
