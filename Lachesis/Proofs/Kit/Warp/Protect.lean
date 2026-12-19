import Proofs.Kit.ByLocation
import Proofs.Kit.Warp.Arrivals
import Proofs.Kit.Warp.Valid

/-!
# Resource words

Each access to a resource word reads the object. The object rules cover
those reads, so the numeric source condition is vacuous. In particular
no store can overwrite a live object without reading it.
-/

namespace Lachesis

theorem Exec.Protected.resource {I : Ids} {E : Type} {G : Exec I E} {l : I.Loc} {done : Prop}
    (hs : G.space l = .res)
    (hr : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → G.Reads e ∧ G.obj e)
    (hat : ∀ {a b}, G.IsMemOp a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b →
      G.In a l → G.In b l → G.AtomicWith a b)
    (hd : ∀ {e}, ¬G.IsInit e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined)
    (ho : done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false) :
    G.Protected l done := by
  refine ⟨fun _ hw hm hi hj ha hb _ => .inl (hat (.inr hw) hm hi hj ha hb),?_,
    fun _ _ hi _ hl => hd hi hl,?_,?_,?_,fun _ => ho⟩
  · intro r _ h hi he hl
    exact (Bool.false_ne_true (he.symm.trans (hr (.inl h) hi hl).2)).elim
  · intro _ _ _ _ _ hw hi _ hl
    exact hw.2 (hr (.inr hw.1) hi hl).1
  · intros; simp [hs]
  · rintro _ _ ⟨_,_,hl,_⟩
    simp [hs] at hl

namespace Warp

open Lachesis.Front

theorem protect_meet {ℓ : KLaunch} {d : KDecoded} (hpd : d.paired = false)
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (c w m : Nat) :
    G.Protected (.meet c w m) ((ℓ.prog d).Complete runs) := by
  have hc := meet_counted hpd hr.later he.upTo c w m
  exact .resource (by rw [he.space]; rfl) hc.reads hc.atomic
    (fun _ hl _ h => hc.defined he.upTo ha hl h)
    (fun _ _ hw _ hl _ => hc.owed he.upTo ha hw hl)

end Warp
end Lachesis
