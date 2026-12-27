import Kernels.GatedDelta.Roles

/-! # Argument bits used by the MMA issuers -/

namespace Lachesis.GatedDelta.Setup
open Front Flow

variable {k : KLaunch} {d : KDecoded}

theorem flag_zero (h : Setup k d) {i o : Nat}
    (hi : i ∈ [0,1,2,4]) (ho : o = 1 ∨ o = 2) : activeFlag k i o = 0 := by
  have hz : (k.arg i).field o 1 % 2 = 0 := by
    rcases ho with rfl|rfl
    · exact (h.host.mma i hi).1
    · exact (h.host.mma i hi).2.1
  unfold activeFlag
  rw [a_low (k := 1) (y := 1) (w := 16) rfl (by decide),show 2^1 = 2 from rfl,hz]
  rfl

theorem mask_zero (h : Setup k d) {i o : Nat}
    (hi : i ∈ [0,1,2,4]) (ho : o = 16 ∨ o = 24) : descriptorHalf k i o = 0 := by
  have hz := (h.host.mma i hi).2.2
  have z : (k.arg i).field o 4 = 0 ∧ (k.arg i).field (o+4) 4 = 0 := by
    unfold Nat.field at *
    rcases ho with rfl|rfl <;> omega
  unfold descriptorHalf
  rw [z.1,z.2]
  rfl

theorem flags (h : Setup k d) :
    group2 k ++ group1 k ++ group0 k =
    [(37,0),(41,0),(46,0),(47,0),(52,0),(53,0),(58,0),(59,0),
     (23,0),(27,0),(30,0),(34,0),(12,0),(13,0),(16,0),(20,0)] := by
  simp (disch := decide) only [group0,group1,group2,h.mask_zero,h.flag_zero]
  rfl

end Lachesis.GatedDelta.Setup
#print axioms Lachesis.GatedDelta.Setup.flags
