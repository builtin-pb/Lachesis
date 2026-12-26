import Kernels.TopkMask.BinHistory
import Kernels.TopkMask.RangeEarlier
import Kernels.TopkMask.LaneOthers
import Kernels.TopkMask.RangeNoRace

/-! # From a group of three blocks to a stream

A schedule for each bin is already available in a prefix. Completion
also supplies the winning block and all its stores. This distinction
allows induction through the earlier launches of a partial execution. -/

namespace Lachesis.TopkMask.History
open Front Radix
set_option Elab.async false
variable {S : Launches} (H : History S) (clean : ¬H.X.Failed)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (κ : Fin S.launches.length)

include clean in
theorem plans (prior : ∀ j < κ.val, Ready H.X j) :
    ∀ g < groups S.launches[κ].ℓ, ∀ u < 256, ∀ s < 3, ∃ n D, Timeline T F κ g u s n D := by
  intro g hg u hu s hs
  obtain ⟨C⟩ := Tickets.exists_of T F hg
  obtain ⟨_,hc⟩ := H.call κ
  exact ⟨_,_,Tickets.timeline (C.group clean prior) clean hc hu hs⟩

include clean in
theorem finished_group (g : Nat) (hg : g < groups S.launches[κ].ℓ)
    (prior : ∀ j < κ.val, Ready H.X j)
    (all : ∀ t : S.Thread, t.1 = κ → H.Present t ∧ (T t).path.count = (T t).seq.full.length) :
    ∃ A phase cta N, H.Group κ (rawCounter κ.val g) (counter g) A phase cta N ∧
      H.Exits κ g T F A phase cta N ∧ H.Releases κ g T F A ∧
      ∀ u < 256, ∀ s < 3, ∃ n D, Timeline T F κ g u s n D := by
  obtain ⟨C⟩ := Tickets.exists_of T F hg
  exact ⟨_,_,_,_,C.group clean prior,FinalMarks.exits C.final clean hg
    (fun t ht => (all t ht).1) (fun t ht => (all t ht).2),
    C.releases,H.plans clean T F κ prior g hg⟩

include clean F in
theorem inherited (prev : ∀ t : S.Thread, t.1.val < κ.val → H.Present t ∧
    (T t).path.count = (T t).seq.full.length) : ∀ j < κ.val, Ready H.X j :=
  H.ready_before T F κ prev (H.finished_group clean T F)

theorem race_free (exec : S.prog.Executes H.runs H.X) : ¬H.X.Race := by
  have clean := H.no_failure exec
  obtain ⟨T,prev⟩ := H.ordered clean
  let F := fun t => Classical.choice (T t).finish
  refine H.no_race clean T F (fun κ active =>
    H.plans clean T F κ (H.inherited clean T F κ (prev κ active))) ?_
  intro κ c i A d ready active
  have prior := H.inherited clean T F κ (prev κ active)
  obtain ⟨_,hc⟩ := H.call κ
  have hg : c/3 < groups S.launches[κ].ℓ := by
    have bound := (A.thread 0).2.1.isLt
    rw [A.cta 0 (by decide),congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ.nctas)
      (A.launch 0 (by decide)),hc.nctas] at bound
    omega
  obtain ⟨C⟩ := Tickets.exists_of T F hg
  have P := C.group clean prior
  have slot : (4*i+d)%3 < 3 := by omega
  have others := Tickets.others P clean hc A rfl ready
    (Tickets.timeline P clean hc (by decide) slot)
  exact A.bounds exec clean prior ready others (fun u hu =>
    ⟨_,_,Tickets.timeline P clean hc hu slot⟩)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.race_free
#print axioms Lachesis.TopkMask.History.inherited
