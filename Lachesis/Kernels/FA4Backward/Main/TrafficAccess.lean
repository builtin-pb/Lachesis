import Kernels.FA4Backward.Main.TrafficSkip

/-! # From a shared byte to one of the section's designated accesses -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

theorem Section.fits {A : Act → Prop} (b : Section t A a) (hs : shape t a m r) :
    Fits skip r ∨ A a := by
  cases b with
  | access ok => exact .inr ok
  | bar => exact .inl (skipped (Traffic.bar hs))
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact .inl (skipped shuffled)
  | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := hs
    left
    simp [Fits,exitRecord,Reduce.commit,Reduce.wait,Ev.fp]
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl (withSync (by simp [Ev.fp]))
  | signal sep | poll sep =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    apply skipped
    simp [Fits,signalRecord,pollRecord,Ev.fp]
    exact fun _ _ hl => small sep _ hl
  | report sep =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    apply skipped
    refine ⟨by simp [reported,Ev.fp],?_⟩
    intro st ht
    simp only [reported,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    all_goals
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact small sep
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl read
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact .inl write
  | alloc => exact .inl (take hs)
  | dealloc => exact .inl (give hs)
  | relinquish => exact .inl (skipped (release hs))
  | handle => exact .inl (skipped (Traffic.handle hs))

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.Section.fits
