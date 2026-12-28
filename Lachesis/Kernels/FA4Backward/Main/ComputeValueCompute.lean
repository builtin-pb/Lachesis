import Kernels.FA4Backward.Main.ComputeValueWhere

/-! # Tensor loads of S and dP and stores of P and dS -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Load

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i n k d pc j : Nat}

namespace Skip
open Compute

theorem stats_all {b : Bool} : ∀ a ∈ Stats.actions t b j, Skip t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact stats

theorem spills : ∀ a ∈ Compute.writes t j, Skip t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact store4

theorem signal_pair : ∀ a ∈ signalPair D t pc k, Skip t a :=
  chosen (one signal)

theorem a1769 : ∀ a ∈ Compute.a1769 D t i, Skip t a :=
  optional (append (cons tcWait (cons fence (cons warpBarrier (cons fence (one fence))))) (chosen (one signal)))

theorem notify : ∀ a ∈ Compute.notify D t, Skip t a :=
  append (append (cons tcWait (cons fence (cons bar (cons fence (one fence))))) signal_pair)
    (optional (one signal))

theorem returned : ∀ a ∈ Compute.returned D t, Skip t a :=
  append (cons tcWait (cons fence (cons warpBarrier (cons fence (one fence))))) signal_pair

theorem send : ∀ a ∈ Compute.send t, Skip t a :=
  append (append (one bar) (optional (one signal)))
    (optional (cons fence (cons signal (cons signal (one peer)))))

end Skip

namespace Search
open Compute

theorem scores (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Search t (Location D t) ((statBook D t).baseAt i) (probabilities D t i) := by
  unfold probabilities
  refine join (join (join (join ?_ ?_) (plain Skip.a1769)) ?_) (plain Skip.notify)
  · exact plain (Skip.cons Skip.poll (Skip.cons Skip.poll (Skip.one Skip.fence)))
  · exact cons (.inr (readHere hw hi (by decide) (by decide) rfl))
      (cons (.inr (readHere hw hi (by decide) (by decide) rfl)) empty)
  unfold probActs
  refine join (join (join (plain Skip.stats_all) ?_) (plain Skip.stats_all)) ?_
  · refine cons (.inl Skip.tcWait) (cons (.inl Skip.fence) (cons (.inl Skip.bar)
      (cons (.inl Skip.fence) (cons (.inr (writeHere hw hi (by decide) (by decide) ?_)) empty))))
    simp [writeAt,Stats.actions,a1723,a1735] <;> omega
  refine cons (.inr (writeHere hw hi (by decide) (by decide) ?_)) empty
  simp [writeAt,Stats.actions,a1723,a1735] <;> omega

theorem low (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Search t (Location D t) ((statBook D t).baseAt i + (probabilities D t i).length)
      (lowActs t i) := by
  unfold lowActs
  refine join (join (join ?_ ?_) (plain Skip.stats_all)) ?_
  · exact plain (Skip.cons Skip.poll (Skip.cons Skip.poll (Skip.one Skip.fence)))
  · refine cons (.inr (readHere hw hi (by decide) (by decide) ?_))
      (cons (.inl Skip.tcWait) (cons (.inl Skip.fence) (cons (.inl Skip.bar) (cons (.inl Skip.fence) empty))))
    simp [readAt,Transfer.dStart,a2375] <;> omega
  refine cons (.inr (writeHere hw hi (by decide) (by decide) ?_)) empty
  simp [writeAt,Transfer.dStart,a2375,a2392,Stats.actions] <;> omega

theorem high (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Search t (Location D t) ((statBook D t).baseAt i + (probabilities D t i ++ lowActs t i).length)
      (highActs t i) := by
  unfold highActs
  refine join (join (join (join (join ?_ (plain Skip.stats_all)) ?_)
    (plain (Skip.cons Skip.poll (Skip.one Skip.fence)))) (plain (Skip.optional Skip.spills)))
    (plain (Skip.optional Skip.spills))
  · refine cons (.inr (readHere hw hi (by decide) (by decide) ?_))
      (cons (.inl Skip.tcWait) (cons (.inl Skip.bar) empty))
    simp [readAt,Transfer.dStart]
  refine cons (.inr (writeHere hw hi (by decide) (by decide) ?_)) empty
  simp [writeAt,Transfer.dStart,a2544,Stats.actions] <;> omega

theorem iteration (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Search t (Location D t) ((statBook D t).baseAt i) (Compute.iteration D t i) :=
  join (join (join (join (join (scores hw hi) (low hw hi)) (high hw hi))
    (plain Skip.returned)) (plain Skip.spills)) (plain Skip.send)

end Search
end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Search.iteration
