import Kernels.SparseAttention.MemoryBankCore
import Kernels.SparseAttention.Secure

/-! # Bytewise safety throughout the pipeline bank -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c p : Nat} {e : H.E} {done : Prop}

private theorem protect_word (C : Clock H) (c : Fin k.nctas) (w : Address)
    (hp : w.val ≤ p ∧ p < w.val+8) : Secure H (sm c p) done := by
  obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := H.graph
  refine ⟨?_,Sources.of_fed ?_,?_,?_,?_,?_,?_⟩
  · intro a b ne _ _ ni nj ha hb _
    obtain ⟨_,_,hx,x⟩ := C.contact (w := w) ni hp ha
    obtain ⟨_,_,hy,y⟩ := C.contact (w := w) nj hp hb
    rcases x.order (w := w) C y (hx.trans hy.symm) ne with h|h|h
    exacts [.inl h,.inr (.inl h),.inr (.inr (.inl h))]
  · intro r _ rd ni plain hr _ _
    obtain ⟨_,_,_,x⟩ := C.contact (w := w) ni hp hr
    cases plain.symm.trans (x.obj rd)
  · intro _ a ni _ ha
    obtain ⟨_,_,_,x⟩ := C.contact (w := w) ni hp ha
    exact (x.sound (w := w) C).1
  · intro a b co _
    exact C.no_overwrite (w := w) hp co
  · intro _ _ _ _ _ _
    rw [space]
    nofun
  · intro _ a remote
    obtain ⟨_,_,hx,x⟩ := C.contact (w := w) remote.not_init hp remote.2.1
    exact (remote.2.2.2 (by rw [x.origin,hx,home]; rfl)).elim
  · intro _ _ a _ ni ha _
    obtain ⟨_,_,_,x⟩ := C.contact (w := w) ni hp ha
    exact (x.sound (w := w) C).2

theorem Clock.protect (C : Clock H) (hp : Cell p) (ni : ¬H.X.IsInit e)
    (mem : H.X.IsMemOp e) (hit : H.X.In e (sm c p)) : Secure H (sm c p) done := by
  have hc := C.in_bounds hp ni mem hit
  unfold Cell at hp
  let w : Address := ⟨8*(p/8),by unfold Cell;omega,by omega⟩
  exact protect_word C ⟨c,hc⟩ w (by dsimp [w]; omega)

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Clock.protect
