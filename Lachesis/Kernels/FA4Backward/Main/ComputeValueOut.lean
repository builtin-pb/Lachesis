import Kernels.FA4Backward.Main.ComputeValueSearch

/-! # The common prologue, relay and tensor-map loader issue no tensor-memory accesses -/

namespace Lachesis.Backward.Main.Tensor.Skip
open Front Setup Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc p k i : Nat}

theorem together {g} : Skip t (Main.together t pc false g) := by
  rintro _ _ ⟨⟨_,rfl⟩,_⟩
  exact synced

theorem seed {c} : Skip t (fixed (Main.seed t p c)) :=
  normal (by simp [Trigger,Main.seed])

theorem init : ∀ a ∈ Init.program D t, Skip t a := by
  have empty : ∀ a ∈ ([] : List Act), Skip t a := by simp
  unfold Init.program Init.init Init.meeting Init.seeds
  repeat' first
    | refine append ?_ ?_
    | refine optional ?_
    | refine chosen ?_
    | refine cons ?_ ?_
    | exact empty
    | exact fence
    | exact together
    | exact seed

theorem lead : ∀ a ∈ Load.lead D t, Skip t a := by
  unfold Load.lead prologue
  refine append (append ?_ (append ?_ init)) (one together)
  · have start : Skip t (fixed Entry.start) := normal (by simp [Trigger,Entry.start])
    exact cons start (cons broadcast (cons broadcast (one broadcast)))
  unfold loader
  split
  · exact one elect
  simp

theorem relay : ∀ a ∈ Relay.program D t ++ [fixed exitRecord], Skip t a := by
  refine append ?_ (one exit)
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  suffices ∀ a ∈ Relay.step D t j, Skip t a from this y hit
  unfold Relay.step Relay.notifyPeer Relay.giveLocal Relay.giveBack
  exact cons poll (append (append (append (chosen (cons fence (one signal)))
    (optional (chosen (one signal)))) (one poll)) (optional (chosen (cons fence (one signal)))))

theorem inputs : ∀ y ∈ Load.program D t ++ [fixed exitRecord], Skip t y := by
  unfold Load.program
  refine append (append ?_ (append ?_ ?_)) (one exit)
  · unfold Load.start
    repeat' first
      | refine chosen ?_
      | refine optional ?_
      | refine append ?_ ?_
      | refine cons ?_ ?_
      | exact broadcast
      | exact poll
      | exact tile
      | exact bulk
      | exact signal
      | simp only [List.not_mem_nil,false_implies,implies_true]
  · intro a ha
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
    suffices ∀ y ∈ Load.step D t j, Skip t y from this a hit
    unfold Load.step
    repeat' first
      | refine chosen ?_
      | refine optional ?_
      | refine append ?_ ?_
      | refine cons ?_ ?_
      | exact broadcast
      | exact fence
      | exact poll
      | exact tile
      | exact bulk
      | exact signal
      | simp only [List.not_mem_nil,false_implies,implies_true]
  unfold Load.drain Load.waits Load.wake
  repeat' first
    | refine chosen ?_
    | refine optional ?_
    | refine append ?_ ?_
    | refine cons ?_ ?_
    | exact broadcast
    | exact poll
    | exact tile
    | exact bulk
    | exact signal
    | simp only [List.not_mem_nil,false_implies,implies_true]

end Lachesis.Backward.Main.Tensor.Skip
#print axioms Lachesis.Backward.Main.Tensor.Skip.inputs
#print axioms Lachesis.Backward.Main.Tensor.Skip.lead
