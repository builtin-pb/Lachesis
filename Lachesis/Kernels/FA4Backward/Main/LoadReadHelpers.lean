import Kernels.FA4Backward.Main.LoadReadMark

/-! # Numerical work between the statistics handshakes -/

namespace Lachesis.Backward.Main.Load.Helper
open Front Setup Main.Compute

variable {S : Launches} {t : S.Thread} {D : Setup S} {pc i o q : Nat} {ps : List Nat}

theorem chunks {dot : Bool} {g : Nat} :
    ∀ a ∈ Stats.actions t dot g, Off ps t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .stats

theorem before : ∀ a ∈ Compute.before t, Off ps t a :=
  Off.cons .bar (Off.cons .broadcast (Off.one .broadcast))

theorem step1 (free : 96 ∉ ps) : ∀ a ∈ a1769 D t i, Off ps t a := by
  unfold a1769 prior post96
  exact Off.optional (Off.append (Off.cons .tcWait
    (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence)))))
    (Off.chosen (Off.one (.signal free))))

theorem probs : ∀ a ∈ probActs t, Off ps t a := by
  unfold probActs
  refine Off.append (Off.append (Off.append chunks ?_) chunks) (Off.one .tcStore)
  exact Off.cons .tcWait (Off.cons .fence
    (Off.cons .bar (Off.cons .fence (Off.one .tcStore))))

theorem pair (free : q ∉ ps) : ∀ a ∈ signalPair D t pc q, Off ps t a :=
  Off.chosen (Off.one (.signal free))

theorem writes : ∀ a ∈ Compute.writes t o, Off ps t a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .store4

theorem inputs : ∀ a ∈ a2392 t, Off ps t a :=
  Off.cons .tcLoad (Off.cons .tcWait (Off.cons .fence (Off.cons .bar (Off.one .fence))))

theorem high : ∀ a ∈ a2544 t, Off ps t a :=
  Off.cons .tcLoad (Off.cons .tcWait (Off.one .bar))

theorem lowRest : ∀ a ∈ a2392 t ++ Stats.actions t true 0 ++ a2500 t, Off ps t a :=
  Off.append (Off.append inputs chunks) (Off.one .tcStore)

theorem stored : ∀ a ∈ a2544 t ++ Stats.actions t true 1 ++ a2652 t, Off ps t a :=
  Off.append (Off.append high chunks) (Off.one .tcStore)

theorem upper (free : 104 ∉ ps) : ∀ a ∈ highActs t i, Off ps t a := by
  unfold highActs reuse Issuer.waitAt
  exact Off.append (Off.append (Off.append stored (Off.cons (.poll free) (Off.one .fence)))
    (Off.optional writes)) (Off.optional writes)

theorem returned (free : 88 ∉ ps) : ∀ a ∈ Compute.returned D t, Off ps t a := by
  unfold Compute.returned
  exact Off.append (Off.cons .tcWait (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence)))))
    (pair free)

theorem exchange (free : 344 ∉ ps) : ∀ a ∈ a2740 t, Off ps t a := by
  unfold a2740 a2743
  exact Off.optional (Off.cons .fence (Off.cons (.signal free) (Off.cons (.signal free) (Off.one (.peer free)))))

end Lachesis.Backward.Main.Load.Helper
#print axioms Lachesis.Backward.Main.Load.Helper.exchange
