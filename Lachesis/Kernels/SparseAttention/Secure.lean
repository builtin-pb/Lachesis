import Kernels.SparseAttention.Execution
import Proofs.Kit.ByLocation

/-! # Checks at one location, allowing unwritten global bytes

An unwritten global input can supply a data read. Returns still gives a
number. Local and Tensor Memory have the additional ReadsLeftover check. -/

namespace Lachesis.SparseAttention
open Front Exec

variable {k : KLaunch} {d : KDecoded}

def Numbers (H : History k d) : Prop :=
  ∀ {e}, H.X.Reads e → H.X.obj e = false → ∃ n, H.X.rv e = .num n

def Sources (H : History k d) (l : Loc) : Prop :=
  ∀ {r w}, H.X.obj r = false → H.X.rf w l r →
    (H.X.wv w).obj = false ∧
    (H.X.space l = .local ∨ H.X.space l = .tmem → H.X.wv w ≠ .leftover)

structure Secure (H : History k d) (l : Loc) (done : Prop) : Prop where
  order : ∀ {a b}, a ≠ b → H.X.Writes a → H.X.IsMemOp b → ¬H.X.IsInit a → ¬H.X.IsInit b →
    H.X.In a l → H.X.In b l → (H.X.SameUnit a b → (H.X.operand? b).any (· != .acc)) → H.X.AtomicWith a b ∨ H.X.Cause a b ∨ H.X.Cause b a ∨ H.X.SameWrite a b
  feed : Sources H l
  defined : Numbers H → ∀ {e}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l → ∀ op ∈ H.X.acc? e, op.2.defined
  overwrite : ∀ {a b}, H.X.co a b → (∀ x, H.X.co a x → ¬H.X.co x b) → (H.X.wv a).obj → H.X.WriteOnly b →
    ¬H.X.IsInit b → H.X.In a l → H.X.In b l → False
  nonlocal : Numbers H → ∀ {e}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l → H.X.strong e → H.X.space l ≠ .local
  lifetime : done → ∀ {e}, H.X.Remote e l → H.X.InLifetime (H.X.home l) e
  owed : Numbers H → done → ∀ {a}, H.X.Writes a → ¬H.X.IsInit a → H.X.In a l →
    (∀ b, ¬H.X.co a b) → (H.X.wv a).owed = false

variable {H : History k d} {l : Loc}

theorem Sources.of_fed (f : H.X.FedAt l) : Sources H l := by
  intro r w ho he
  obtain ⟨hw,hr,hl,hl'⟩ := H.ok.wf.rf_wf _ _ _ he
  rcases f hr hr.not_init ho hl' hw hl with ⟨_,hn⟩|hc|⟨x,hx,hxl,hc,hne,hb⟩
  · rw [hn]; exact ⟨rfl,by simp⟩
  · exact (H.ok.not_cause_rf he hc).elim
  · exact (H.ok.no_read_overwritten he hx hxl
      (by rintro rfl; exact H.ok.wf.co_irrefl _ hc) hne hb hc).elim

theorem Secure.of_data {T : H.E → Prop} {done : Prop}
    (ha : H.X.Admitted)
    (classify : ∀ {e}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l → T e)
    (initial : ∀ {w e}, T e → H.X.In e l → H.X.IsInit w → H.X.In w l → (H.X.wv w).obj = false)
    (data : ∀ {e}, T e → H.X.Data e)
    (origin : ∀ {e}, T e → H.X.In e l → H.X.originCta e = H.X.home l)
    (num : ∀ {e}, T e → H.X.Writes e → ∃ n, H.X.wv e = .num n)
    (order : ∀ {e x}, T e → T x → H.X.In e l → H.X.In x l → H.X.Writes e → e ≠ x →
      (H.X.SameUnit e x → (H.X.operand? x).any (· != .acc)) →
      H.X.Cause e x ∨ H.X.Cause x e)
    (cover : ∀ {e}, T e → H.X.In e l → H.X.Reads e →
      ∃ x, T x ∧ H.X.Writes x ∧ H.X.In x l ∧ x ≠ e ∧ H.X.Cause x e) :
    Secure H l done := by
  have h : H.X.Protected l done := Protected.of_data ha classify initial data origin num order cover
  refine ⟨h.order,Sources.of_fed h.feed,?_,h.overwrite,?_,h.lifetime,?_⟩
  · intro hf e hi hm hl op hop
    obtain ⟨ho,_,hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf hr ho)
  · intro _ e hi hm hl hs
    exact ((data (classify hi hm hl)).2.1 hs).elim
  · intro _ _ a hw hi hl _
    obtain ⟨_,hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv]
    rfl

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Secure.of_data
