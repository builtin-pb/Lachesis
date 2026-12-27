import Kernels.AllReduce.Slot.Build

/-! # Every access to a communication buffer lies within the three turns -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control}
  (B : Buffers A) {r b : Nat} {e : H.E}

include B in
theorem bound (hr : r < 8) (hop : H.X.IsMemOp e) (no : ¬H.X.IsInit e)
    (hit : H.X.In e (byte r b)) : b < 3*C.size := by
  let w := b / 4 * 4
  have al : w % 4 = 0 := by unfold w; omega
  have hm : byte r b ∈ globalBytes r w 4 :=
    globalBytes.mem.mpr ⟨b%4,by omega,by unfold byte w; rw [show b / 4 * 4 + b%4 = b by omega]⟩
  have hw : w < 3*C.size := by
    obtain ⟨j,(send|clear)|read⟩ := B.uses hr al hm hop no hit
    · obtain ⟨_,_,_,_,_,_,_,_,u,-⟩ := B.sends send
      exact (u.bounds H.contract).1
    · obtain ⟨p,hp,_,lt⟩ := (B.clears clear).2.1
      change w < (C.prior j).clearBase p + (C.prior j).due p at lt
      exact lt.trans_le (((H.contract.clear_range (B.slots.clear_size hr clear).le hp).2.2).trans
        (Nat.mul_le_mul_right _ (by omega)))
    · obtain ⟨_,_,_,_,_,_,_,u,-⟩ := B.seen read
      exact (u.bounds H.contract).1
  have := H.contract.room.2.1
  unfold w at hw
  omega

end Lachesis.AllReduce.History.Buffers
