import Kernels.FA4Backward.Main.ComputeStart

/-! # The four fragments of one compute lane

The two loads of S and the two of dP are 64 columns apart. P and
dS use half as many columns in their packed representation. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (group)

def readCol (t : S.Thread) (d g : Nat) := 256*d + 32*group t + 64*g
def writeCol (t : S.Thread) (d g : Nat) := 256*d + 16*group t + 32*g

theorem read_bound (t : S.Thread) {d g : Nat} (hd : d < 2) (hg : g < 2) :
    readCol t d g+32 ≤ 512 := by have a := group_bound t; unfold readCol; omega

theorem write_bound (t : S.Thread) {d g : Nat} (hd : d < 2) (hg : g < 2) :
    writeCol t d g+16 ≤ 512 := by have a := group_bound t; unfold writeCol; omega

def bit128 (j : Nat) := AluOp.apply (.and 32) [j,128]
def flag (j : Nat) := AluOp.apply (.shr 32 false) [bit128 j,7]
def high (j : Nat) := AluOp.apply (.and 32) [AluOp.apply (.shl 32) [j,16],6291456]
def score (j : Nat) :=
  AluOp.apply (.or 32) [high j,AluOp.apply (.shr 32 false) [bit128 j,2]]
def common (j : Nat) :=
  AluOp.apply (.or 32) [high j,AluOp.apply (.shl 32) [flag j,5]]
def packed (j : Nat) :=
  AluOp.apply (.sub 32) [common j, AluOp.apply (.shl 32) [flag j,4]]

private def addressesAt (j : Nat) :=
  let row := FA4Causal.Act.tcAdr (j/32)
  let g := j/32/4%2
  score j = row (0+32*g+0) ∧
    AluOp.apply (.or 32) [score j,64] = row (0+32*g+64) ∧
    packed j = row (0+16*g+0) ∧
    AluOp.apply (.add 32) [packed j,32] = row (0+16*g+32) ∧
    AluOp.apply (.or 32) [common j,256] = row (256+32*g+0) ∧
    AluOp.apply (.or 32) [common j,320] = row (256+32*g+64) ∧
    AluOp.apply (.add 32) [packed j,256] = row (256+16*g+0) ∧
    AluOp.apply (.add 32) [packed j,288] = row (256+16*g+32)

set_option maxHeartbeats 5200000 in
private theorem all_addresses : ∀ j < 512, addressesAt j := by
  unfold addressesAt
  decide +kernel

theorem addresses (h : Active D t) :
    let j := tid t
    score j = Reduce.address t (readCol t 0 0) ∧
    AluOp.apply (.or 32) [score j,64] = Reduce.address t (readCol t 0 1) ∧
    packed j = Reduce.address t (writeCol t 0 0) ∧
    AluOp.apply (.add 32) [packed j,32] = Reduce.address t (writeCol t 0 1) ∧
    AluOp.apply (.or 32) [common j,256] = Reduce.address t (readCol t 1 0) ∧
    AluOp.apply (.or 32) [common j,320] = Reduce.address t (readCol t 1 1) ∧
    AluOp.apply (.add 32) [packed j,256] = Reduce.address t (writeCol t 1 0) ∧
    AluOp.apply (.add 32) [packed j,288] = Reduce.address t (writeCol t 1 1) :=
  all_addresses _ (D.main_bounds t h.launch).1

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.addresses
