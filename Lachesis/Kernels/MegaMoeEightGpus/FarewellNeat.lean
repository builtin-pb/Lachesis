import Kernels.MegaMoeEightGpus.FarewellSites

/-! # The launch's own uses of the grid's two words and of the count of the calls are in order -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {o p : Nat}

theorem grid_lines : ∀ x ∈ headT, x.2.1 < 20 → (x.1 = 1049 ∨ x.1 = 1050) ∧ x.2.1 = 0 ∧ x.2.2 = 4 ∨ (x.1 = 5783 ∨ x.1 = 5784) ∧ x.2.1 = 4 ∧ x.2.2 = 8 ∨ (x.1 = 1056 ∨ x.1 = 1080) ∧ x.2.1 = 16 ∧ x.2.2 = 20 := by decide

namespace World
/-- What a thread does at one of a gate's two lines it does for the whole GPU. -/
theorem gate_use (hg : (o, p) ∈ gates) {e : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = p ∨ W.pc t i = p + 1) : ∃ op : Op Empty .thread, op.scope? = some .gpu ∧ W.H.ev e = .own t (t, i) j (.acc ⟨bytesOf k k.r o 4, op⟩) := by
  have hi := in_run h
  have hp := past_of h
  rcases hpc with hpc | hpc
  · obtain ⟨v, pk, h3, -⟩ := gate_rec hg hi hp hpc
    obtain ⟨rfl, h4⟩ := sole_ev h hi h3
    exact ⟨_, rfl, h4 ▸ h⟩
  · obtain ⟨c, u0, u1, h3, -⟩ := gate_poll hg hi hp hpc
    rcases duo_ev h hi h3 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;> exact ⟨_, rfl, h4 ▸ h⟩

/-- **The blocks' adds and polls are atomic, and the call is counted after it is read.** `H` says who touches the head of the buffer (`use_head`). -/
theorem grid_neat (U : W.X.Each Uses) (H : ∀ {e : W.E} {o : Nat}, W.Mine e → W.H.IsMemOp e → o < 37632 → W.H.In e (buf k o) → HeadUse W e k.r o) : NeatBuf W 0 20 := fun n h1 h2 => by
  refine ⟨fun {e} hm hmo hl => (U k.κ W.set ⟨e, hm⟩).words hm hmo W.set.gpu (by unfold At.words; omega) hl, fun {a b} ha hb ne wa mb la lb _ => ?_⟩
  have ma : W.H.IsMemOp a := .inr wa
  have use : ∀ {e}, W.Mine e → W.H.IsMemOp e → W.H.In e (buf k n) → ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧
      ((∃ g ∈ gates, (W.pc t i = g.2 ∨ W.pc t i = g.2 + 1) ∧ g.1 ≤ n ∧ n < g.1 + 4) ∨ (W.pc t i = 1056 ∨ W.pc t i = 1080) ∧ 16 ≤ n) := fun {e} hm hmo hl => by
    obtain ⟨t, i, j, b, g1, _, _, _, _, _, _, _, x, hx, g2, g3, g4⟩ := H hm hmo (by omega) hl
    refine ⟨t, i, j, b, g1, ?_⟩
    rw [← g2]
    rcases grid_lines x hx (by omega) with ⟨q, q1, q2⟩ | ⟨q, q1, q2⟩ | ⟨q, q1, q2⟩
    · exact .inl ⟨(0, 1049), by decide, q, by omega, by omega⟩
    · exact .inl ⟨(4, 5783), by decide, q, by omega, by omega⟩
    · exact .inr ⟨q, by omega⟩
  obtain ⟨t, i, j, x, a1, a2⟩ := use ha ma la
  obtain ⟨u, i', j', y, b1, b2⟩ := use hb mb lb
  rcases a2 with ⟨g, hg, a2, a3⟩ | ⟨a2, a3⟩ <;> rcases b2 with ⟨g', hg', b2, b3⟩ | ⟨b2, b3⟩
  · have e1 := gate_o hg
    have e2 := gate_o hg'
    obtain rfl : g = g' := by
      rcases e1 with ⟨e1, e3⟩ | ⟨e1, e3⟩ <;> rcases e2 with ⟨e2, e4⟩ | ⟨e2, e4⟩
      · exact Prod.ext (e1.trans e2.symm) (e3.trans e4.symm)
      · omega
      · omega
      · exact Prod.ext (e1.trans e2.symm) (e3.trans e4.symm)
    obtain ⟨_, s1, q1⟩ := gate_use hg a1 a2
    obtain ⟨_, s2, q2⟩ := gate_use hg b1 b2
    exact .inl (gate_strong q1 q2 s1 s2).atomic
  · have := gate_o hg; omega
  · have := gate_o hg'; omega
  · obtain ⟨t, i, v, c1, c2⟩ := writes16 ha wa (b := n - 16) (by omega) (by rw [show 16 + (n - 16) = n by omega]; exact la)
    rcases b2 with b2 | b2
    · obtain ⟨_, _, hr, -⟩ := at1056 (in_run b1) (past_of b1) b2
      have b1 := sole_rec b1 hr
      exact .inr (.inr (.inl (W.ha.base_cause (count_read c1 b1 c2 b2 (by simp [Exec.tcgen05, c1]) (by simp [Exec.tcgen05, b1])) (proxy_own b1 (by simp)) (proxy_own c1 (by simp)) (by simp [Exec.address, c1, b1, Ev.fp]))))
    · exact absurd (step_once (step_at c1 c2) (step_at b1 b2)) ne
end World
end Lachesis.MegaMoeEightGpus
