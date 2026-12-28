import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.FinalRun

/-! # The compute epilogue visits barrier five once, at its final arrival

The counted syncs use barriers 1 and 2. Shared spills and reductions
start in the K and V regions, far above the four handle bytes. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Handle

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {pc p s : Nat} {x : Grad}

private theorem src_lower (t : S.Thread) (x : Grad) : 292 ≤ src t x := by
  unfold src region
  split <;> omega

theorem burst_outside : ∀ a ∈ burst t pc x s, Outside t a := by
  unfold burst
  refine cons_outside tcLoad_outside (cons_outside tcWait_outside ?_)
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  have := src_lower t x
  exact store4_outside (by unfold offset; omega)

theorem issue_outside : ∀ a ∈ issue D t pc x s, Outside t a := by
  dsimp only [issue]
  have one : ∀ a ∈ picked D t pc [reduce D t x s], Outside t a :=
    picked_outside (one_outside (cpReduce_outside (src_lower t x)))
  refine gate_outside ?_
  split
  · exact append_outside one (cons_outside commit_outside (one_outside wait_outside))
  exact one

theorem ready_outside (sep : p+8 ≤ 288 ∨ 292 ≤ p) :
    ∀ a ∈ ready t p, Outside t a :=
  append_outside (cons_outside (poll_outside sep) (one_outside fence_outside))
    (gate_outside (cons_outside (poll_outside (by decide)) (one_outside fence_outside)))

theorem opening_outside : ∀ a ∈ opening D t, Outside t a := by
  unfold opening release
  exact append_outside (picked_outside (one_outside (signal_outside (by decide))))
    (ready_outside (by decide))

private theorem not_five (t : S.Thread) : bid t ≠ 5 := by
    intro e
    have h : group t+1 = 5 := congrArg Fin.val e
    unfold group at h
    omega

theorem sync_outside : ∀ a ∈ syncActs t pc, Outside t a :=
  cons_outside fence_outside (one_outside (bar_outside (not_five t)))

theorem finish_outside : ∀ a ∈ finishStrip t pc, Outside t a :=
  cons_outside (bar_outside (not_five t)) (one_outside warpBarrier_outside)

/-- All actions through the final Tensor Memory fence. -/
def middle (D : Setup S) (t : S.Thread) := (path D t).dropLast

private theorem peel (g : List Act) (a : Act) : (g++[a]).dropLast = g := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem program_eq (D : Setup S) (t : S.Thread) :
    program D t = middle D t ++ [.barrier t 2876 5 416 false,Main.fixed exitRecord] := by
  change program D t = middle D t ++ [arrive t,Main.fixed exitRecord]
  unfold program middle path k1
  rw [← List.append_assoc _ _ [arrive t],← List.append_assoc _ _ [arrive t],peel,
    List.append_assoc _ [arrive t] [Main.fixed exitRecord],
    show [arrive t] ++ [Main.fixed exitRecord] = [arrive t,Main.fixed exitRecord] by rfl]

theorem outside (a : Act) (ha : a ∈ middle D t) : Outside t a := by
  suffices ∀ b ∈ middle D t, Outside t b from this a ha
  unfold middle path k1
  rw [← List.append_assoc _ _ [arrive t],← List.append_assoc _ _ [arrive t],peel]
  refine append_outside ?_ (append_outside (append_outside sync_outside issue_outside)
    (append_outside finish_outside (one_outside fence_outside)))
  refine append_outside (append_outside (append_outside ?_ burst_outside) ?_) burst_outside
  · refine append_outside (append_outside (append_outside (append_outside opening_outside
      burst_outside) ?_) burst_outside) ?_
    · unfold v0
      exact append_outside (append_outside sync_outside issue_outside) sync_outside
    unfold v1
    exact append_outside (append_outside sync_outside issue_outside)
      (append_outside finish_outside (ready_outside (by decide)))
  unfold k0
  exact append_outside (append_outside sync_outside issue_outside) sync_outside

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.program_eq
#print axioms Lachesis.Backward.Main.Final.outside
