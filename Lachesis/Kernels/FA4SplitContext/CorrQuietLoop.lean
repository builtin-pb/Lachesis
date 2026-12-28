import Kernels.FA4SplitContext.CorrPassive

/-! # Only the epilogue can perform a regular store -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p : Launched} {c : FA4SplitContext.Call}
  {b j u x tid : Nat} {a : Entry (Option Nat × Loc)} {A : Nat → Nat → Factors}
  {e : Env Reg (Option Nat × Loc)} {F : Final}

theorem lead_free (h : a ∈ lead c p t) : Passive a := by
  simp only [lead,scan,loads,Tile.rounds,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with h|h|h|h|h|(h|h|h)|h|h|h|h|h|h|h <;>
    try (subst a; first | exact .load | exact .wg | exact .bar (by decide) | exact .arrive | exact .meeting)
  · unfold fetch at h
    split at h <;> simp at h
    subst a
    exact .load
  unfold requestCount at h
  split at h <;> simp at h
  subst a
  exact .load

theorem cue_free (h : a ∈ cue c p t b) : Passive a := by
  simp only [cue,List.append_assoc,List.mem_append] at h
  rcases h with h | h | h
  · exact lead_free h
  · simp only [choices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|h|rfl|rfl|rfl <;> try first | exact .meeting | exact .load
    unfold prior at h
    split at h <;> simp at h
    subst a
    exact .meeting
  simp only [sizes,beginBars,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|(rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;>
    first | exact .load | exact .bar (by decide) | exact .arrive

private theorem small_free {v : Nat → Nat} {f : Nat}
    (h : a ∈ slab e x tid u j f v) : Passive a := by
  simp only [slab,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .tc
  exact .scaled

theorem sweep_free {f : Nat} {v : Nat → Nat → Nat}
    (h : a ∈ sweep e x tid u f v) : Passive a := by
  simp only [sweep,List.append_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|h|h|h|h|h|h|h|h|rfl|rfl|rfl <;>
    first | exact .fence | exact .tcDone | exact small_free h

private theorem one_free {g : Nat → Factors} (h : a ∈ one t g u) : Passive a := by
  simp only [one,stage,signal,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|h)|rfl|rfl <;>
    try first | exact .bar (by decide) | exact .load | exact .meeting | exact .arrive
  split at h
  · cases h
  exact sweep_free h

theorem series_free (h : a ∈ series t A j) : Passive a := by
  induction j with
  | zero => cases h
  | succ j ih =>
    rw [series,List.mem_append,List.mem_append] at h
    rcases h with h|h|h
    · exact one_free h
    · exact one_free h
    exact ih h

theorem stats_free (h : a ∈ stats e x tid u F) : Passive a := by
  simp only [stats,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact .bar (by decide) | exact .load | exact .arrive | exact .wait | exact .fence

theorem closing_free (h : a ∈ closing e) : Passive a := by
  simp only [closing,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .bar (by decide)
  exact .endStep

theorem handoff_free {mem : Nat → Nat → List (Option Nat × Loc)} {who : Fin 32}
    (h : a ∈ handoff e mem who b) : Passive a := by
  simp only [handoff,pickup,List.mem_append,List.mem_cons] at h
  rcases h with rfl|rfl|h|rfl|rfl|rfl|h
  · exact .wait
  · exact .meeting
  · split at h <;> simp at h
    subst a
    exact .arrive
  · exact .wait
  · exact .quad
  · exact .arrive
  exact closing_free h

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.series_free
