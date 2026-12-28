import Kernels.FA4SplitContext.MatrixProgressRounds

/-! # Every active and idle consumer and matrix lane finishes -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}

theorem Drive.finish (A : Drive σ B t) :
    (∀ k<2*Soft.size B, ∃ e, A.main.Gave k e) ∧
    ∀ v : S.Thread, v.1.val=1 → v.2.1.val=t.2.1.val → v.2.2.val<416 → σ.Finished v := by
  obtain ⟨ready,returned,early⟩ := A.finished
  refine ⟨returned,?_⟩
  intro v hv hx tid
  rcases lt_or_ge v.2.2.val 384 with lt|ge
  · exact early v hv hx lt
  rcases A.bank.round.peers v hv with fin|⟨b,wait⟩
  · exact fin
  exfalso
  rcases Finish.stopped A.bank.round A.bank.soft A.bank.corr hv (by omega) wait with
    ⟨u,hu,ux,hw,_,e,wait⟩|⟨u,hu,ux,hw,halt⟩
  · exact σ.waiting wait (early u hu (ux.trans hx) hw)
  have lane : MatrixLane t.2.1.val u := ⟨hu,ux.trans hx,hw⟩
  have ticket := σ.H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [A.bank.owner,←lane.2.1] at ticket
  have live := ticket.2.1.trans_le (c.tickets_mono B.hb)
  rcases halt with ⟨idle,_⟩|⟨d,hd,lo,hi,parity⟩
  · exact live.not_ge idle
  have same := (Call.request_of_ticket live).unique
    (show d<c.batch ∧ _ from ⟨hd,lo,hi⟩)
    (show B.b<c.batch ∧ _ from ⟨B.hb,ticket.1,ticket.2.1⟩)
  subst d
  exact A.quiet ready lane parity

theorem Bank.finish (A : Bank σ t B) (M : Reader σ.H B l) (supply : Supply σ) :
    (∀ k<2*Soft.size B, ∃ e, M.Gave k e) ∧
    ∀ v : S.Thread, v.1.val=1 → v.2.1.val=t.2.1.val → v.2.2.val<416 → σ.Finished v := by
  have same := A.owner.symm.trans M.owner
  let D : Drive σ B l := ⟨M,⟨A.round,M.lane.1,M.owner,A.soft,A.corr,A.mailbox⟩,supply⟩
  rw [same]
  exact D.finish

theorem unassigned (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<416)
    (high : c.tickets c.batch ≤ t.2.1.val) : σ.Finished t := by
  have early {v : S.Thread} (hv : v.1.val=1) (hx : v.2.1.val=t.2.1.val)
      (tid : v.2.2.val<384) : σ.Finished v := by
    have dead := high.trans_eq hx.symm
    rcases lt_or_ge v.2.2.val 256 with lt|ge
    · rcases rnd.peers v hv with ok|⟨b,wait⟩
      · exact ok
      exact (Soft.idle_progress C K rnd hv lt dead wait (allocated rnd C K hv)).elim
    exact idle rnd C K hv (by omega) dead
  rcases lt_or_ge t.2.2.val 384 with lt|ge
  · exact early ht rfl lt
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · exact fin
  exfalso
  rcases Finish.stopped rnd C K ht (by omega) wait with
    ⟨u,hu,hx,hw,_,e,wait⟩|⟨u,hu,hx,hw,halt⟩
  · exact σ.waiting wait (early hu hx hw)
  rcases halt with ⟨_,_,_,_,_,_,_,_,_,_,get,_⟩|⟨d,hd,lo,hi,parity⟩
  · exact silent_idle get
  exact (hi.trans_le (c.tickets_mono hd)).not_ge (high.trans_eq hx.symm)

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Bank.finish
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.unassigned
