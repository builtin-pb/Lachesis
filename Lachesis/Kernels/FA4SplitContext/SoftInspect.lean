import Kernels.FA4SplitContext.SoftBank

/-! # Initial row, barrier and address expressions for the eight softmax warps -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow
set_option maxRecDepth 16384

def upper (tid : Nat) := (AluOp.setp .gt 32 true).apply [tid/32,3]
def rowBase (tid : Nat) := (AluOp.selp).apply [64,0,upper tid]
def laneBase (tid : Nat) := (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,16],6291456]
def slotBase (tid : Nat) := (AluOp.selp).apply [4,0,upper tid]
def groupOf (tid : Nat) :=
  let m := (AluOp.shr 32 true).apply [tid/32,31]
  let n := (AluOp.shr 32 false).apply [m,30]
  (AluOp.and 32).apply [(AluOp.add 32).apply [tid/32,n],4294967292]
def rowOf (tid : Nat) :=
  let hi := (AluOp.selp).apply [128,0,upper tid]
  let lo := (AluOp.and 32).apply [tid,127]
  (AluOp.shl 32).apply [(AluOp.or 32).apply [hi,lo],2]

set_option maxHeartbeats 1400000 in
theorem addresses {tid : Nat} (hw : tid < 256) :
    (AluOp.selp).apply [1,0,upper tid] = stage tid ∧
    (AluOp.or 32).apply [rowBase tid,laneBase tid] = addr tid 0 ∧
    (AluOp.or 32).apply [addr tid 0,32] = addr tid 32 ∧
    (AluOp.add 32).apply [addr tid 32,16] = addr tid 48 ∧
    rowOf tid = 4*tid := by
  have table : ∀ x : Fin 256,
      (AluOp.selp).apply [1,0,upper x] = stage x ∧
      (AluOp.or 32).apply [rowBase x,laneBase x] = addr x 0 ∧
      (AluOp.or 32).apply [addr x 0,32] = addr x 32 ∧
      (AluOp.add 32).apply [addr x 32,16] = addr x 48 ∧ rowOf x = 4*x.val := by decide +kernel
  exact table ⟨tid,hw⟩

theorem barrier_id {tid : Nat} (hw : tid < 256) :
    (AluOp.add 32).apply [(AluOp.add 32).apply
      [(AluOp.sub 32).apply [tid/32,groupOf tid],slotBase tid],3] = (syncId tid).val := by
  change _ = tid/32%4 + if tid/128 = 0 then 3 else 7
  unfold groupOf slotBase upper
  have h : tid/128=tid/32/4 := by omega
  rw [h]
  have lim : tid/32 < 8 := by omega
  generalize tid/32=w at lim ⊢
  have l : w < 8 := by omega
  interval_cases w <;> rfl

theorem bank_offset {tid : Nat} (hw : tid < 256) :
    (AluOp.shl 32).apply [stage tid,3] = 8*stage tid := by
  rcases (by have := inside hw; omega : stage tid = 0 ∨ stage tid = 1) with a|a <;> rw [a] <;> rfl

theorem address {tid : Nat} (hw : tid < 256) (off : Nat) (small : off ≤ 208) :
    (AluOp.add 32).apply [1024+8*stage tid,off] = loc tid off := by
  have := inside hw
  unfold loc flag
  rw [a_add]
  omega

end Lachesis.FA4SplitContext.Soft
