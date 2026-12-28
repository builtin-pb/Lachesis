import Kernels.FA4SplitContext.CorrTile
import Proofs.Kit.Flow.Arith

/-! # Producer vectors in one row of the shared tile
Only the first eight addresses require a swizzle. The other three
planes use the same eight with offsets in multiples of 16384. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Tile

def atVec (u tid j : Nat) := 1024 + pad u (tid%128) j

def bump (tid k : Nat) :=
  let bit := (AluOp.and 32).apply [tid,k]
  if k = 1 then AluOp.selp.apply [2^32-16,16,(AluOp.setp .ne 32 false).apply [bit,0]]
  else AluOp.selp.apply [16*k,2^32-16*k,(AluOp.setp .eq 32 false).apply [bit,0]]

def firstAddr (u tid : Nat) :=
  let mask := (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,7],16256]
  let start := (AluOp.add 32).apply [1024,mask]
  let raw := (AluOp.add 32).apply [start,3072+65536*u]
  let sel := (AluOp.and 32).apply [(AluOp.shr 32 false).apply [raw,3],112]
  (AluOp.xor 32).apply [sel,raw]

def placed (u tid : Nat) : Prop :=
    firstAddr u tid = atVec u tid 0 ∧
    (AluOp.add 32).apply [atVec u tid 0,bump tid 1] = atVec u tid 1 ∧
    (AluOp.add 32).apply [atVec u tid 0,bump tid 2] = atVec u tid 2 ∧
    (AluOp.add 32).apply [atVec u tid 2,bump tid 1] = atVec u tid 3 ∧
    (AluOp.add 32).apply [atVec u tid 0,bump tid 4] = atVec u tid 4 ∧
    (AluOp.add 32).apply [atVec u tid 4,bump tid 1] = atVec u tid 5 ∧
    (AluOp.add 32).apply [atVec u tid 4,bump tid 2] = atVec u tid 6 ∧
    (AluOp.add 32).apply [atVec u tid 6,bump tid 1] = atVec u tid 7

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem scatter {u tid : Nat} (hu : u < 2) (ht : tid < 512) :
    placed u tid := by
  have facts : ∀ a : Fin 2, ∀ b : Fin 512, placed a.val b.val := by
    unfold placed
    decide +kernel
  exact facts ⟨u,hu⟩ ⟨tid,ht⟩

theorem plane {u tid j : Nat} (hu : u < 2) (hj : j < 32) :
    ofInt 32 ((atVec u tid (j%8) : Int) + ↑(16384*(j/8) : Nat)) = atVec u tid j := by
  have lt := (pad_bound hu (Nat.mod_lt tid (by decide)) hj).2
  have eq : (atVec u tid (j%8) : Int) + ↑(16384*(j/8) : Nat) = ↑(atVec u tid j) := by
    unfold atVec pad
    rw [Nat.mod_mod]
    omega
  rw [eq]
  exact ofInt_nat (by unfold atVec; omega)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.scatter
