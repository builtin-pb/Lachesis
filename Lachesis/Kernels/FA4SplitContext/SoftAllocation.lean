import Kernels.FA4SplitContext.SoftStart
import Kernels.FA4SplitContext.SoftRegion

/-! # The first 384 participants of barrier two

On the first two meetings every arrival is already represented in
the partial execution, even if the caller is held at the barrier.
The last 32 seats belong to the allocating warp. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Matrix.Gate (phases)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}

theorem leading (C : Certified H) (R : Corr.Fix.Certified H)
    (ht : t.1.val=1) (hw : t.2.2.val<384) : Leading H t := by
  rcases lt_or_ge t.2.2.val 256 with soft|corr
  · rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
    · obtain ⟨B,owner⟩ := live_block H live
      have run := C.active ht soft B owner
      simp only [trace,priorBlock,initialScan,scan,List.append_assoc,List.cons_append] at run
      exact ⟨2165,2166,2167,_,_,rfl,run⟩
    have run := C.idle ht soft idle
    simp only [standby,initialScan,scan,List.append_assoc,List.cons_append] at run
    exact ⟨2165,2166,2167,_,_,rfl,run⟩
  have warp : t.2.2.val/128=2 := by omega
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := live_block H live
    have run := R.active ht warp B owner
    simp only [Corr.Fix.Block.itinerary,Corr.Fix.Block.trace,Corr.Fix.Block.script,
      Corr.Fix.cue,Corr.Fix.lead,Corr.Fix.scan,List.append_assoc,List.cons_append] at run
    exact ⟨3321,3322,3323,_,_,rfl,run⟩
  have run := R.idle ht warp idle
  simp only [Corr.Fix.standby,Corr.Fix.lead,Corr.Fix.scan,List.append_assoc,List.cons_append] at run
  exact ⟨3321,3322,3323,_,_,rfl,run⟩

variable (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
  (rnd : σ.Round 1) (ht : t.1.val=1)
include C R rnd ht

theorem entered (hw : t.2.2.val<384) : Entered σ.H t := by
  let m := setupCount (t.2.2.val/32)
  have stat (u : S.Thread) (hu : u.1.val=1) (uw : u.2.2.val/32=t.2.2.val/32) :
      EntryStatus σ.H u m := by
    unfold m
    rw [←uw]
    exact (leading C R hu (by omega)).status rnd hu
  have first (u : S.Thread) (hu : u.1.val=1) (uw : u.2.2.val/32=t.2.2.val/32) :
      ¬ Missing σ.H u m := by
    rintro ⟨v,hv,_,same,no⟩
    exact no (stat v hv (same.trans uw)).1
  have both (u : S.Thread) (hu : u.1.val=1) (uw : u.2.2.val/32=t.2.2.val/32) :=
    (stat u hu uw).2.resolve_left (first u hu uw)
  refine (both t ht rfl).2.resolve_left ?_
  rintro ⟨v,hv,_,same,no⟩
  exact no (both v hv same).1

theorem allocated
    (matrix : ∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val/32=12 →
      Entered σ.H u) :
    (phases σ.H).Filled t.2.1.val 0 := by
  intro d hd
  change d<416 at hd
  obtain ⟨u,hu,hx,tid⟩ := W15.at_lane σ.H ht (l:=d) (by omega)
  have present : Entered σ.H u := by
    rcases lt_or_ge d 384 with soft|mma
    · exact entered C R rnd hu (by omega)
    exact matrix u hu hx (by omega)
  rw [←hx,←tid]
  exact present

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.allocated
