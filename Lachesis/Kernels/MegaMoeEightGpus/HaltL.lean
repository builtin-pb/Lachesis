import Kernels.MegaMoeEightGpus.HaltW

/-! # At which lines a thread may halt -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

theorem wait_lines : ((List.range len).all fun p => (meetForm (line p).2 || soloK (line p).2 || (match (line p).2 with | .cpBulk .. | .tcSt .. | .redAsync .. | .trap => true | _ => false)) && (!waitK (line p).2 || (line p).1.isNone)) = true := by decide +kernel

namespace World
/-- **Who halts, and not at its warp's meeting, is at a line that waits**; and its record is the line's. -/
theorem Halts.wait (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) : waitK (line (W.pc t i)).2 = true ∧ (line (W.pc t i)).1 = none ∧ ∃ rc : Rec, (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ ∃ m : Nat, (rc.own[j]?).bind (·[m]?) = some (Ev.acc a) := by
  obtain ⟨m, hm⟩ := h.at_
  have hlt := h.lt
  have hr := List.getElem?_eq_getElem hlt
  have N := W.nx hr
  have hm' := (own_of hr).1 hm
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · exfalso
      rw [(N.fails rfl h1).1] at hm'
      rcases j with _ | j
      · rcases m with _ | m <;> simp at hm'
      · simp at hm'
  have h1 := List.all_eq_true.1 wait_lines _ (List.mem_range.2 N.lt)
  rw [Bool.and_eq_true] at h1
  have hw : waitK (line (W.pc t i)).2 = true := by
    by_contra hw
    refine hno ?_
    obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
    rw [show line (W.pc t i) = _ from hl] at hw
    rw [hl] at h1
    unfold Valid at hv
    rw [N.fetch, hl] at hv
    obtain ⟨st, h2, h3⟩ := Option.bind_eq_some_iff.1 hm'
    rcases post_of_step hv with ⟨-, told, pick, hst⟩ | ⟨-, h4, -⟩
    · obtain ⟨hk, sm, v, h4⟩ := no_wait h1.1 (by simpa using hw) hst (List.mem_of_getElem? h2) (List.mem_of_getElem? h3) h.blocks
      rw [N.whole hl hk, W.set.peers, meet_word] at h4
      exact ⟨sm, v, h4⟩
    · rw [h4] at h2; simp at h2
  refine ⟨hw, ?_, _, hr, hv, m, hm'⟩
  have h2 := h1.2
  rw [show line (W.st t i).pc = line (W.pc t i) from rfl, hw] at h2
  simpa using h2
end World
end Lachesis.MegaMoeEightGpus
