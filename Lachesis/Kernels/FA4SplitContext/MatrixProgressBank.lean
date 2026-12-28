import Kernels.FA4SplitContext.MatrixProgressGate
import Kernels.FA4SplitContext.MatrixProgressLocal
import Kernels.FA4SplitContext.MatrixLifetimeWait

/-! # Filling a correction gate from score publications and prior returns -/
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

structure Bank (σ : Stall c S p f a) (t : S.Thread) (B : Block c) : Prop where
  round : σ.Round 1
  launch : t.1.val=1
  owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val
  soft : Soft.Certified σ.H
  corr : Corr.Fix.Certified σ.H
  mailbox : W15.Returns σ.H

def Scores (H : History c S p f a) (x h j : Nat) :=
  ∀ i < j, ∃ e, Soft.Feed.Commit H x h i e

def Returned (H : History c S p f a) (x h j : Nat) :=
  ∀ i < j, ∀ d < 128, ∃ e, returned H x h i d e

namespace Bank
variable (A : Bank σ t B)
include A

theorem active : Team σ (Lane t.2.1.val 2) (B.itinerary σ.H) where
  rnd := A.round
  launch _ ht := ht.launch
  warp := by
    rintro _ _ ⟨_,hx,hw⟩ hv vy vw
    exact ⟨hv,vy.trans hx,by omega⟩
  paths v lane := ⟨_,A.corr.active lane.launch lane.group B (A.owner.trans lane.cta.symm)⟩

theorem quotas {s : S.Thread} (lane : Lane t.2.1.val 2 s) : (Gate.phases σ.H).Filled s.2.1.val 0 :=
  allocated A.round A.soft A.corr lane.launch

theorem sent (hu : h<2) (hj : j<Soft.size B+1)
    (scores : ∀ i < Soft.size B, i ≤ j → ∃ e, Soft.Feed.Commit σ.H t.2.1.val h i e)
    (answers : Returned σ.H t.2.1.val h j) :
    Sent σ.H t.2.1.val h j := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  intro g d ld
  obtain ⟨s,hs,hx,tid⟩ := W15.at_lane σ.H A.launch (l:=128*h+32*g.val+d) (by omega)
  have small : s.2.2.val<256 := by omega
  have pos : seat s=d := by unfold seat; split <;> omega
  have eq : sub s=g := by apply Fin.ext; unfold sub;simp only;omega
  have stage : Soft.stage s.2.2.val=h := by unfold Soft.stage;omega
  by_contra missing
  rw [←pos,←eq,←stage,←hx] at missing
  obtain ⟨v,hv,vx,vw,need⟩ := Soft.missing_gate A.soft A.corr D G A.mailbox A.round
    hs small (A.owner.trans hx.symm) hj missing
  have who : Soft.stage v.2.2.val=h := by unfold Soft.stage;omega
  rcases need with first|⟨i,hi,le,test⟩|⟨i,hi,k,hk,lack⟩
  · exact first (allocated A.round A.soft A.corr hv)
  · have M := Soft.Feed.driver (x:=t.2.1.val) (Soft.Feed.schedule σ.frame D G R hu)
    exact Soft.Feed.score_absent A.soft A.round hv (by omega) (vx.trans hx) who hi
      (Soft.Feed.producers σ.frame D G R A.corr hu)
      M (Soft.Feed.recycled σ.frame A.soft A.corr hu M (Soft.Feed.terminal σ.frame D G R hu))
      test (scores i hi le)
  rw [vx,hx,who] at lack
  exact lack (answers i hi k hk)

end Bank
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
