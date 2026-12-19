import Proofs.FA4Clc.Output.History
import Proofs.FA4Clc.Matrix.Products
import Proofs.FA4.Output.Incoming

/-!
# The bf16 descriptor of each actual multiplication

Read both the operands and the choice from the very step that
produced the record. The eight issues are present for QK and PV
at every position of the CTA's key stream.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b : Block w} {z j n i row col h a v : Nat} {t : Thread ℓ} {r : StepOut Loc} {o : Bool}
  {X Y O : Nat → Nat}

open FA4.Matrix (Engine mmaIssue left right reads dest)
open FA4.Out (AccAt OperandAt Piece Prefix word16)
open Lachesis.Float (f32 bf16)

namespace Matrix

theorem Execution.recorded (H : Execution w f tape G) (ht : Engine f w.home t)
    (hj : j < 8) (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul o j) :
    (timeline w f G).Recorded w.home f G b o j t n r (b.product o j) := by
  have rec₀ := H.matrix.mul_record H.unpaired H.space hr ht hj hp
  refine ⟨ht,hj,hr,hp,rec₀,by cases o <;> rfl,?_,?_⟩
  · intro hn
    cases o <;> simp [Block.product,Paths.product,FA4.Matrix.qk,FA4.Matrix.pv,hn]
  intro i e x hi he ha
  have issue : Issue f G t (b.mul o j) i := ⟨n,r,mmaIssue (b.product o j),hr,hp,by rw [rec₀.1]; rfl,hi⟩
  have te : Touch f G t (b.mul o j) i e := by
    refine ⟨issue,?_⟩
    rcases ha with ⟨_,_,_,_,rfl⟩ | ⟨_,rfl⟩
    · exact .inl ⟨_,_,_,he⟩
    exact .inr ⟨_,_,he⟩
  have iss : G.asyncOp i = some (mmaIssue (b.product o j)) := by simp [Exec.asyncOp,hi]
  refine ⟨te,?_,?_⟩
  · intro arg
    refine ⟨ht,hj,issue.point,?_,arg.imp_right (fun h => ⟨h.1,?_⟩)⟩
    · cases o <;> exact ⟨_,te.edge.2,iss⟩
    have hx := h.2
    cases o <;> simp [Block.product,Paths.product,FA4.Matrix.qk,FA4.Matrix.pv] at hx ⊢ <;> tauto
  rintro rfl h k hk
  exact ⟨ht,hj,issue.point,⟨te.edge.2,iss⟩,h,Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩

end Matrix

open Lachesis.FA4Clc.Proof.Matrix (timeline)

/-- The cell at the end of the eight-piece chain. -/
abbrev Result (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : Block w) (o : Bool) (row col : Nat) :=
  (timeline w f G).word G w.home b o 7 row col

abbrev Incoming (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : Block w) (row : Nat) := (timeline w f G).Incoming w.home f G b b.z row

namespace TileRun
variable (H : TileRun w f tape G)
include H

theorem incoming (b : Block w) (hr : row < 128) : ∃ O, Incoming f G b row O := by
  obtain ⟨t,ht⟩ := H.matrix.engine
  obtain ⟨n,hn,hp⟩ := H.reached (Fin.ext ht.cta) (H.matrix.matrix.first b true ht)
  have U := H.matrix.recorded ht (by decide : 0 < 8) (List.getElem?_eq_getElem hn) hp
  exact U.incoming H.facts H.sound (z:=b.z) (by change (!(b.z == 0) || (0:Nat) != 0) = _; cases b.z <;> rfl) hr

theorem multiply (hr : row < 128) (hc : col < 128)
    (lhs : ∀ {t : Thread ℓ} {j n : Nat} {r : StepOut Loc} {A : Val},
      (timeline w f G).Recorded w.home f G b o j t n r (b.product o j) →
      OperandAt r 0 (left t.1 (b.product o j)) (if o then .tmem else .src) A →
      ∀ k < 16, A.part 16 (16*row+k) = some (X (16*j+k)))
    (rhs : ∀ {t : Thread ℓ} {j n : Nat} {r : StepOut Loc} {B : Val},
      (timeline w f G).Recorded w.home f G b o j t n r (b.product o j) →
      OperandAt r 1 (right t.1 (b.product o j)) .src B →
      ∀ k < 16, B.part 16 (16*col+k) = some (Y (16*j+k)))
    (init : ∀ {t : Thread ℓ} {j n : Nat} {r : StepOut Loc},
      (timeline w f G).Recorded w.home f G b o j t n r (b.product o j) →
      j = 0 → AccAt r (b.product o j).accumulate row col z)
    (hv : Numerics.chain (Numerics.dot ⟨.tc,bf16,bf16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      X Y z 8 = some v) : Result f G b o row col v := by
  obtain ⟨t,ht⟩ := H.matrix.engine
  let W := fun j => (timeline w f G).word G w.home b o j row col
  refine FA4.Out.reduce (W:=W) (fmt:=bf16) (a:=X) (b:=Y) (c:=z) (j:=8) hr hc ?_ le_rfl hv
  intro j hj y prev
  obtain ⟨n,hn,hp⟩ := H.listed (Fin.ext ht.cta) (Matrix.multiply_at b o ht.warp hj)
  have h := List.getElem?_eq_getElem hn
  have U := H.matrix.recorded ht hj h hp
  obtain ⟨s,s',dst,q,tr,k,id,en,cs,hx,step⟩ := H.matrix.matrix.mul_step h ht hj hp
  refine ⟨(ℓ.prog d).env t,_,b.product o j,t.1,U.record,Warp.env_pair H.matrix.unpaired t,
    ?_,?_,?_,?_,?_,⟨s,s',dst,q,k,tr,id,en,cs,hx,step⟩,?_,fun _ hb => rhs U hb,
    U.carry H.facts H.valid hr hc prev (init U),fun _ hw _ he => U.emits H.facts hw hr hc he⟩
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · change HEq (Mma.arith _ ℓ.arch) _
    rw [H.contract.arch]
    cases o <;> dsimp [Mma.arith, Block.product, Paths.product, FA4.Matrix.qk, FA4.Matrix.pv] <;>
      rw [show MmaKind.f16.k = 16 by decide] <;> rfl
  intro A ha
  rw [show (b.product o j).aTmem = o by cases o <;> rfl] at ha
  exact lhs U ha

#print axioms incoming
#print axioms multiply
end TileRun
end Lachesis.FA4Clc.Proof
