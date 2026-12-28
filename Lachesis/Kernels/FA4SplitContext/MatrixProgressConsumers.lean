import Kernels.FA4SplitContext.MatrixProgressEnd
import Kernels.FA4SplitContext.MatrixProgressStats
import Kernels.FA4SplitContext.SoftProgress

/-! # Score and accumulator commits suffice for every consumer to finish -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}


theorem Bank.softmax (A : Bank σ t B)
    (scores : ∀ h < 2, Scores σ.H t.2.1.val h (Soft.size B))
    (returns : ∀ h < 2, Returned σ.H t.2.1.val h (Soft.size B+1))
    (ht : u.1.val=1) (same : u.2.1.val=t.2.1.val) (hw : u.2.2.val<256) :
    σ.Finished u := by
  rcases A.round.peers u ht with fin|⟨b,wait⟩
  · exact fin
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  obtain ⟨_,_,v,hv,vx,vw,_,_,need,_⟩ := Soft.progress A.soft A.corr A.round ht hw D G A.mailbox
    (A.owner.trans same.symm) wait
  let h := Soft.stage v.2.2.val
  have hu : h<2 := by unfold h Soft.stage;omega
  exfalso
  rcases need with first|⟨i,hi,rfl,test⟩|⟨i,hi,_,k,hk,lack⟩
  · exact first (allocated A.round A.soft A.corr hv)
  · have M := Soft.Feed.driver (x:=t.2.1.val) (Soft.Feed.schedule σ.frame D G R hu)
    exact Soft.Feed.score_absent A.soft A.round hv (by omega) (vx.trans same) rfl hi
      (Soft.Feed.producers σ.frame D G R A.corr hu)
      M (Soft.Feed.recycled σ.frame A.soft A.corr hu M (Soft.Feed.terminal σ.frame D G R hu))
      test (scores h hu i hi)
  rw [vx,same] at lack
  exact lack (returns h hu i hi k hk)

theorem Bank.consumers (A : Bank σ t B)
    (scores : ∀ h < 2, Scores σ.H t.2.1.val h (Soft.size B))
    (paid : ∀ h < 2, ∃ e, Corr.Fix.Overlay.Signal σ.H t.2.1.val h e)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H)
      (fun v => B.cursor σ.H (2*turns c B.b B.s) v)) :
    ∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val<384 → σ.Finished u := by
  have first := A.statistics (h:=0) (by decide) (scores _ (by decide))
    (R.same (fun v _ => (B.out_begin σ.H v).symm))
  have rest := A.rendered (by decide) (A.consume (h:=0) (by decide) (paid _ (by decide)) first)
  have second := A.statistics (h:=1) (by decide) (scores _ (by decide)) rest
  have full := A.rendered (by decide) (A.consume (h:=1) (by decide) (paid _ (by decide)) second)
  intro u hu same tid
  rcases lt_or_ge u.2.2.val 256 with low|high
  · refine A.softmax scores ?_ hu same low
    intro h hh
    interval_cases h
    · exact A.final_ack (by decide) first
    exact A.final_ack (by decide) second
  exact A.correction full ⟨hu,same,by omega⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Bank.consumers
