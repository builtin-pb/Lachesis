import Kernels.SparseAttention.Secure
import Proofs.Kit.Warp.Protect

/-! # Resource checks do not depend on any data read -/

namespace Lachesis.SparseAttention
open Front Exec

theorem Secure.resource {k : KLaunch} {d : KDecoded} {H : History k d} {l : Loc} {done : Prop}
    (hs : H.X.space l = .res)
    (hr : ∀ {e}, H.X.IsMemOp e → ¬H.X.IsInit e → H.X.In e l → H.X.Reads e ∧ H.X.obj e)
    (hat : ∀ {a b}, H.X.IsMemOp a → H.X.IsMemOp b → ¬H.X.IsInit a → ¬H.X.IsInit b →
      H.X.In a l → H.X.In b l → H.X.AtomicWith a b)
    (hd : ∀ {e}, ¬H.X.IsInit e → H.X.In e l → ∀ op ∈ H.X.acc? e, op.2.defined)
    (ho : done → ∀ {a}, H.X.Writes a → ¬H.X.IsInit a → H.X.In a l →
      (∀ b, ¬H.X.co a b) → (H.X.wv a).owed = false) :
    Secure H l done := by
  have base := Protected.resource hs hr hat hd ho
  refine ⟨base.order,?_,fun _ _ hi _ hl => hd hi hl,base.overwrite,?_,base.lifetime,fun _ => ho⟩
  · intro r _ obj edge
    obtain ⟨_,read,_,hl⟩ := H.ok.wf.rf_wf _ _ _ edge
    have ni : ¬H.X.IsInit r := by
      rintro ⟨_,_,init⟩
      simp [Reads,acc?,init] at read
    exact (Bool.false_ne_true (obj.symm.trans (hr (.inl read) ni hl).2)).elim
  · intros; simp [hs]

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Secure.resource
