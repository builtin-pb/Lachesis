import Kernels.MegaMoeEightGpus.PlainG

/-! # Which of its own places a kernel touches -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **Of its own places a kernel touches a byte of a block's shared array, a cell, an allocator, a hand-over byte, or a place that is safe**: a word by which threads meet, or a parameter. -/
theorem use_own (hx : k.prog.Executes W.X.all W.H) (hf : ¬W.H.Failed) {e : W.E} {p : Front.Loc} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hl : W.H.In e (k.own p)) : Good k (k.own p) ∨ W.H.Protected (k.own p) (k.prog.Complete W.X.all) := by
  obtain ⟨l0, hK, h0⟩ := hM.kind hmo hl
  have fl : ∀ (u : Thread k) (i : Nat) (r : Rec), (W.runs u)[i]? = some r → r.fails = false := fun u i r hr => by
    by_contra h
    refine hf ?_
    rw [Bool.not_eq_false, StepOut.fails, List.any_eq_true] at h
    obtain ⟨st, h1, h2⟩ := h
    obtain ⟨y, h3, h4⟩ := List.any_eq_true.1 h2
    obtain rfl : y = .fail := by cases y <;> first | rfl | cases h4
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h3
    obtain ⟨e', he'⟩ := hx.own_event (t := k.th u) (i := i) (k := j) (j := n) ((own_of hr).2 (by rw [hj]; exact hn))
    exact ⟨e', _, _, _, he'⟩
  have byte_ : ∀ {q : Front.Loc}, (∀ i b, q ≠ .heap i b) → k.byte (k.own q) = k.own q := fun h => byteOf_own h
  have same : ∀ {q : Front.Loc}, (∀ i b, q ≠ .heap i b) → l0 = k.own q → k.own p = k.own q := fun h1 h2 => by rw [h0, h2, byte_ h1]
  rcases hK with (⟨c, hc, o, ho, h1⟩ | ⟨c, hc, x, hx', y, hy, h1⟩ | ⟨c, hc, h1 | h1⟩) | ⟨q, hq, j, h1⟩ | ⟨i, b, -, h1⟩ | ⟨q, h1, hw⟩
  · exact .inl (.inl ⟨c, hc, o, ho, by rw [sm_def] at h1 ⊢; exact same (by intro _ _ h; cases h) h1⟩)
  · exact .inl (.inr (.inl ⟨c, hc, x, hx', y, hy, same (by intro _ _ h; cases h) h1⟩))
  · exact .inl (.inr (.inr ⟨c, hc, .inl (same (by intro _ _ h; cases h) h1)⟩))
  · exact .inl (.inr (.inr ⟨c, hc, .inr (same (by intro _ _ h; cases h) h1)⟩))
  · right
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hq
    rw [same (by intro _ _ h; cases h) h1]; exact safe_par hx hm
  · rw [h1, k.byte_heap] at h0; cases h0
  · have e1 : k.own p = k.own q := same (by rintro _ _ rfl; cases hw) h1
    rw [e1]; right
    cases q <;> first | (cases hw; done) | skip
    · exact safe_bar W _ _
    · exact safe_round W _ _
    · exact safe_meet W _ _ _ _
    · exact safe_wg W hx fl _ _

end World
end Lachesis.MegaMoeEightGpus
