import Proofs.FA4.Output.Product
import Proofs.FA4.Output.Incoming

/-! # The recorded matrix product at a static tile -/

namespace Lachesis.FA4.Out.History

open Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}
  {o : Bool} (H : History d f G)

include H

theorem recorded (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul o j) :
    (timeline f G c).Recorded c f G b o j t n r (Matrix.product (keys ℓ) (b.mul o j)) := by
  have hm := ht.mul b o hj
  refine ⟨ht,hj,hr,hp,H.matrix.multiply hm hr hp,?_,?_,?_⟩
  · rw [b.at_mul o hj]; cases o <;> rfl
  · intro hn
    rw [b.at_mul o hj]
    cases o <;> simp [Part.op,pv,qk,hn]
  intro i e a hi he ha
  have iss : G.asyncOp i = some (mmaIssue (Matrix.product (keys ℓ) (b.mul o j))) :=
    by simp [Exec.asyncOp,hi]
  have te : Touch f G t (b.mul o j) i e := ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,
    _,he,.inl ⟨hm,iss,ha⟩⟩
  rw [b.at_mul o hj] at iss
  refine ⟨te,?_,?_⟩
  · intro acc
    refine ⟨ht,hj,te.1,?_,acc.imp_right (fun h => ⟨h.1,?_⟩)⟩
    · cases o <;> exact ⟨_,te.edge.2,iss⟩
    have hx := h.2
    rw [b.at_mul o hj] at hx
    cases o <;> simp [Part.op,pv,qk] at hx ⊢ <;> tauto
  rintro rfl h k hk
  exact ⟨ht,hj,te.1,⟨te.edge.2,iss⟩,h,Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩

#print axioms recorded
end Lachesis.FA4.Out.History
