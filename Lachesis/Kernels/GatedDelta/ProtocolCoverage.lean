import Kernels.GatedDelta.ProtocolWatch

/-! # Every earlier use has a query

Each channel listed for a warp has its waits in the projection for
the entire task. The inequalities also put each wait strictly below
the cut of the next turn through that word. -/

namespace Lachesis.GatedDelta.Protocol

variable {n j u lane w : Nat} {x : Channel} {b : Bool}

private theorem two (hj : j < n) (hn : n % 2 = 0) :
    ∃ a < n/2, j = 2*a ∨ j = 2*a+1 := by
  exact ⟨j/2, by omega, by omega⟩

local macro "ticked" : tactic => `(tactic|
  (simp [Wanted, wait, post, first, inverse, state, finish, load, fill, second, fetch,
      List.mem_cons, or_and_right, exists_or, following, turns,
      nextCut, backCut, fullCut, Channel.depth, prefetch, single, pair]
   <;> (try split_ifs)
   <;> omega))

set_option maxHeartbeats 2000000 in
theorem coverage {elect : Bool} (hn : n % 2 = 0) (watch : (x,b) ∈ observers w)
    (hj : j < n + extra x) (hu : u < turns x) :
    Wanted x b j u (body w lane elect n) := by
  unfold observers at watch
  unfold body
  simp only
  split_ifs at watch ⊢ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at watch
  · rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp [extra, turns] at hj hu
      obtain ⟨a,ha,rfl | rfl⟩ := two hj hn
    all_goals apply Wanted.step ha
    all_goals (first | subst u | interval_cases u) <;> ticked
  · by_cases h : j < n
    · apply Wanted.left
      apply Wanted.right
      apply Wanted.step h
      rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals
        simp [turns] at hu
        unfold state
        split <;> (first | subst u | interval_cases u) <;> ticked
    · apply Wanted.right
      rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals simp [extra,turns] at hj hu; try omega
      rw [show j = n by omega,show u = 0 by omega]
      ticked
  · rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp [extra,turns] at hj hu
      obtain ⟨a,ha,rfl | rfl⟩ := two hj hn
    all_goals apply Wanted.step ha
    all_goals (first | subst u | interval_cases u) <;> cases elect <;> ticked
  · rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp [extra, turns] at hj hu
      apply Wanted.step hj
      rw [show u = 0 by omega]
      cases elect <;> ticked
  · rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp [extra, turns] at hj hu
      apply Wanted.step hj
      (first | subst u | interval_cases u) <;> cases elect <;> ticked
  · rcases watch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [extra,turns] at hj hu
    rotate_left 2
    · apply Wanted.right
      apply Wanted.step hj
      unfold store
      apply Wanted.right
      rw [show u = 0 by omega]
      ticked
    all_goals
      rw [show u = 0 by omega]
      by_cases early : j < 4
      · apply Wanted.left
        apply Wanted.step (show j < min n 4 by omega)
        ticked
      · apply Wanted.right
        apply Wanted.step (show j-4 < n by omega)
        unfold store
        apply Wanted.left
        rw [show j-4+4 = j by omega, ite_eq_left hj]
        ticked

end Lachesis.GatedDelta.Protocol
