import Proofs.FA4Clc.Matrix.Order
import Proofs.FA4Clc.Matrix.Transfers
import Proofs.FA4.Output.Pipeline

/-! # Causal block positions on the common Tensor Memory timeline -/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Thread Profile Single)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem Execution.facts (H : Execution w f tape G)
    (bounds : ∀ row col, Enclosed G w.home row col) :
    (timeline w f G).Facts w.home d f G where
  toHandoffs := H.handoffs
  admitted := H.admitted
  groups b := b.hg
  inject hg hp := Block.phase_eq hp hg
  oneProduct a hr hp := Single.mma
    (H.matrix.mul_record H.unpaired H.space hr a.engine a.piece hp)
  oneLane {t i e b j op row col n r} m hr hp := by
    obtain ⟨ho,us,hu,len,words⟩ := H.matrix.lane_record
      (H.next_live (List.getElem?_eq_some_iff.mp hr).1) hr m.cta m.valid hp
    exact Single.lane ho hu len words
  mul_lt {b b' o j k} h := by
    rcases h with h|⟨rfl,h⟩
    · exact Block.mul_before o h
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    change (b.mul o j).pc < (b.mul o k).pc
    simp only [Block.mul,Paths.mulPC]; split_ifs <;> omega
  lane_lt := H.handoffs.lane_order Block.tile Block.z (fun b => 1+w.extra b.tile)
    Block.phase_lt (fun hg hp => Block.phase_eq hp hg)
    (by intro b op j; cases op <;> exact ⟨rfl,rfl⟩) (fun m => m.valid)
    (by intro b j k hj; simp only [Block.lane,Block.atKey,Block.softPC]; split_ifs <;> omega)
    (by intro b j; simp [Block.lane,Block.afterKey]; split <;> omega)
  bounds tw tr hl hl' hn lx := by
    refine (bounds _ _ (Touch.edge tw).2 (Touch.edge tr).2 hl hl' hn lx).imp_right (Or.imp_right ?_)
    rintro ⟨q,iss⟩
    obtain ⟨t,p,tx,-⟩ := H.cell iss lx
    exact ⟨t,p,q,tx⟩

#print axioms Execution.facts
end Lachesis.FA4Clc.Proof.Matrix
