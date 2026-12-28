import Kernels.FA4Backward.Main.ComputeValueRetire

/-! # Transfer brackets within a compute turn

After the initial phase 0, one fence covers both P stores. For dS, the
phase 2 fence covers both stores after the low dP read drains.
The last barrier, phase 4, follows all the store waits. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Compute
open Load (statBook stat_exact)
open Load.Feed (prior_get follow_get)
open private Compute.through3 from Kernels.FA4Backward.Main.ComputeValuePhases

set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j d g h k : Nat}

theorem written_after (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (hg : g < 2) (d : Nat) :
    ∃ z, stage3 D t i (afterLoad d 0) < z ∧ z < writeAt D t i d g ∧
      (Main.actions D t)[z]? = some Issuer.after := by
  by_cases hd : d = 0
  · subst d
    refine ⟨(statBook D t).baseAt i+(5+(a1769 D t i).length+11),?_,?_,?_⟩
    · simp [stage3,afterLoad,untilGate,a1723,a1735,Stats.actions] <;> omega
    · simp only [writeAt,↓reduceIte]; split <;> omega
    apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
    change (iteration D t i)[_]? = _
    unfold iteration probabilities
    iterate 6 apply prior_get
    rw [show 5+(a1769 D t i).length =
      (a1723 t i ++ a1735 t ++ a1769 D t i).length by simp [a1723,a1735]; omega]
    apply follow_get
    rfl
  refine ⟨(statBook D t).baseAt i+((probabilities D t i).length+7),?_,?_,?_⟩
  · simp [stage3,afterLoad,hd,untilGate,a2375] <;> omega
  · simp [writeAt,Transfer.dStart,hd,lowActs,a2375,a2392,Stats.actions] <;> split_ifs <;> omega
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (iteration D t i)[_]? = _
  unfold iteration
  iterate 4 apply prior_get
  apply follow_get
  rfl

theorem read_before_cross (D : Setup S) (t : S.Thread) (i d g : Nat) (hg : g < 2) :
    stage3 D t i (afterLoad d g) ≤ crossAt D t i d := by
  by_cases hd : d=0
  · simp [stage3,untilGate,crossAt,flushAt,beforeFlush,probActs,afterLoad,hd]; omega
  rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
  · simp [stage3,untilGate,crossAt,flushAt,beforeFlush,afterLoad,hd,lowActs,a2392]; omega
  simp [stage3,untilGate,crossAt,flushAt,beforeFlush,afterLoad,hd,highActs,a2544]; omega

theorem store_before_last (D : Setup S) (t : S.Thread) (i d : Nat) :
    flushAt D t i d + 1 < stage3 D t i 4 := by
  by_cases hd : d=0
  · simp [stage3,untilGate,flushAt,beforeFlush,hd,probabilities,a2358,notify]; omega
  simp [stage3,untilGate,flushAt,beforeFlush,hd,returned,a2697]; omega

theorem last_before_turn (D : Setup S) (t : S.Thread) (lt : i < j) :
    stage3 D t i 4 < (statBook D t).baseAt j := by
  apply Load.Book.apart _ lt
  obtain ⟨tail,eq⟩ := Compute.through3 D t i (k:=4) (by decide)
  change _ < (iteration D t i).length
  rw [eq,List.length_append,List.length_cons]
  omega

theorem stored_after_turn (D : Setup S) (t : S.Thread) (i d g : Nat) :
    (statBook D t).baseAt i+2 < writeAt D t i d g := by
  simp only [writeAt,Transfer.dStart,probabilities,a1723,List.length_append,List.length_cons,
    List.length_nil]
  split <;> omega

theorem read_after_turn (D : Setup S) (t : S.Thread) (i d g : Nat) :
    (statBook D t).baseAt i+2 < readAt D t i d g := by
  simp only [readAt,Transfer.dStart,probabilities,a1723,List.length_append,List.length_cons,
    List.length_nil]
  split <;> omega

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.written_after
#print axioms Lachesis.Backward.Main.Tensor.read_before_cross
