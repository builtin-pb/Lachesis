import Kernels.FA4SplitContext.CorrTile
import Kernels.FA4SplitContext.CorrLane
import Kernels.FA4SplitContext.CorrTwin

/-! # Transpose from one row per lane to eight rows of four stripes -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Rows

def dest (tid u : Nat) := 1024 + pad u (bank tid) (tid%8)
def shiftPad (a : Nat) :=
  (AluOp.xor 32).apply [(AluOp.and 32).apply [(AluOp.shr 32 false).apply [a,3],112],a]

def longAddr (tid u : Nat) :=
  let p := (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,4],112]
  let row := (AluOp.shl 32).apply [bank tid,7]
  let src := (AluOp.or 32).apply [row,p]
  let a := (AluOp.add 32).apply [1024,src]
  shiftPad ((AluOp.add 32).apply [a,3072+65536*u])

def shortAddr (tid u : Nat) :=
  let p := (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,4],2032]
  let a := (AluOp.add 32).apply [1024,p]
  shiftPad ((AluOp.add 32).apply [a,3072+65536*u])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem gathered {u tid : Nat} (hu : u<2) (ht : tid<512) :
    longAddr tid u = dest tid u ∧ shortAddr tid u = dest tid u := by
  have facts : ∀ i : Fin 2, ∀ j : Fin 512,
      longAddr j.val i.val = dest j.val i.val ∧ shortAddr j.val i.val = dest j.val i.val := by
    decide +kernel
  exact facts ⟨u,hu⟩ ⟨tid,ht⟩

def pull (tid u j v : Nat) := pad u (bank tid+16*j) (tid%8+8*v)

theorem pull_addr {u tid j v : Nat} (hu : u<2) (hj : j<8) (hv : v<4) :
    ofInt 32 ((dest tid u : Int) + ↑(2048*j+16384*v : Nat)) = 1024+pull tid u j v := by
  have small : bank tid+16*j < 128 := by unfold bank; omega
  have bound := (pad_bound hu small (v:=tid%8+8*v) (by omega)).2
  have loc : (dest tid u : Int) + ↑(2048*j+16384*v : Nat) = ↑(1024+pull tid u j v) := by
    unfold dest pull pad
    rw [show (bank tid+16*j)%8 = bank tid%8 by omega,show (tid%8+8*v)%8 = (tid%8)%8 by omega]
    omega
  rw [loc]
  exact ofInt_nat (by unfold pull; omega)

abbrev Packed := Nat → Nat → Nat → Nat
def pickUp (pc x tid u j v : Nat) (z : Packed) :=
  let off := pull tid u j v
  twins pc (Tile.shared x off 8) (Tile.shared x (off+8) 8) (z j v 0%2^64) (z j v 1%2^64)

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {pc m n : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
theorem extract {u r x y : Nat} (hu : u<2) (z : Packed) (j v : Nat)
    (hj : j<8) (hv : v<4)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.ld .weak (.sp .shared) 8 [x,y]
      (.disp r 32 ↑(2048*j+16384*v : Nat))))
    (src : b.lookup r = some (dest t.2.2.val u))
    (next : Walk (S.prog.env t) n (pc+1) m ((y,z j v 1%2^64)::(x,z j v 0%2^64)::b) tail) :
    Walk (S.prog.env t) (n+1) pc m b (pickUp pc t.2.1.val t.2.2.val u j v z :: tail) := by
  have mem := load_vec H ht hu (r:=bank t.2.2.val+16*j) (v:=t.2.2.val%8+8*v)
    (by unfold bank; omega) (by omega)
  refine get_pair (Tile.text H ht) hp hc ?_ mem (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) next
  rw [opd,src]
  exact congrArg some (pull_addr (tid:=t.2.2.val) hu hj hv)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.extract
