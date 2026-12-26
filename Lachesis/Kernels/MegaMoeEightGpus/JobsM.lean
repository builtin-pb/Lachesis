import Kernels.MegaMoeEightGpus.Jobs13

/-!
# The words by which tasks are taken: the launch's own uses are in order

Draws and polls are atomic to each other, and all before the farewell; the clearings are behind it and store one number. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem taken_lines : ∀ x ∈ headT, x.2.1 < 60 → 28 < x.2.2 → (∃ y ∈ wipes, y.1 = x.1) ∨ x.1 ∈ [2651, 2676] ∨ x.1 ∈ [3089, 3092] ∨ ∃ d ∈ pulls, d.p = x.1 := by decide

namespace World
/-- **A use of a tickets' counter**: an atomic one of its word before the farewell, or a clearing behind it. -/
theorem taken_use {e : W.E} {n : Nat} (hl : W.H.In e (buf k n)) (h1 : 28 ≤ n) (h2 : n < 60) (H : HeadUse W e k.r n) : ∃ (t : Thread k) (i j : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨bytesOf k k.r (n - n % 4) 4, op⟩) ∧
    W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧ ((op.scope? = some .gpu ∨ op.scope? = some .sys) ∧ Fore W t i ∨ op = .write .weak 0 ∧ Aft W t i) := by
  obtain ⟨t, i, j, b, g1, _, _, _, _, _, _, _, x, hx, g2, g3, g4⟩ := H
  have hi := ev_len g1
  have hp := past_of g1
  have word : ∀ {w0 op}, w0 % 4 = 0 → W.H.ev e = .own t (t, i) j (.acc ⟨bytesOf k k.r w0 4, op⟩) → w0 = n - n % 4 := fun {w0 op} h0 h => by
    rw [Exec.In, fp_word W.set.gpu h] at hl
    obtain ⟨b', hb', h3⟩ := mem_word.1 hl
    have h3 : n = w0 + b' := by simpa [bufOf] using h3
    omega
  rcases taken_lines x hx (by omega) (by omega) with ⟨y, hy, h⟩ | h | h | ⟨d, hd, h⟩
  · obtain ⟨-, h3, h4, h5, h6⟩ := wipe_ev g1 hy (h.trans g2).symm
    rw [h3] at g1
    have h7 := word ((by decide : ∀ y ∈ wipes, y.2 % 4 = 0) y hy) g1
    exact ⟨t, i, j, _, h7 ▸ g1, h4, h5, .inr ⟨rfl, h6⟩⟩
  · exact (dead hi.le hp (by rw [← g2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> rw [h] <;> decide)).elim
  · obtain ⟨q, hq, ha⟩ : ∃ q < 2, AskAt (W.pc t i) q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨0, by decide, .inl ⟨g2.symm.trans h, rfl⟩⟩
      · exact ⟨1, by decide, .inr ⟨g2.symm.trans h, rfl⟩⟩
    obtain ⟨c, u0, u1, hr, -⟩ := ask_rec hi hp ha
    obtain ⟨m, hm⟩ : ∃ m, ((W.runs t)[i].own[j]?).bind (·[m]?) = some (Ev.acc b) := by
      obtain ⟨_, m, rc, e1, e2, e3⟩ := own_pos g1
      cases e1
      rw [List.getElem?_eq_getElem hi] at e2; cases e2
      exact ⟨m, e3⟩
    rw [hr] at hm
    obtain ⟨u, v, rfl⟩ : ∃ u v, b = ⟨bytesOf k k.r (28 + 4 * q) 4, .read (.strong .relaxed .sys) u v⟩ := by
      rcases j with _ | _ | j <;> rcases m with _ | m <;> simp at hm <;> exact ⟨_, _, hm.symm⟩
    have h7 := word (by omega) g1
    exact ⟨t, i, j, _, h7 ▸ g1, by simp [Exec.tcgen05, g1], proxy_own g1 (by simp), .inl ⟨.inr rfl, draw_early hi hp (.inr (by rcases ha with h | h <;> omega))⟩⟩
  · have hpc : W.pc t i = d.p := (h.trans g2).symm
    obtain ⟨u, q', k1, -⟩ := pull_rec hd hi hp hpc
    obtain ⟨rfl, k2⟩ := rec_one g1 (List.getElem?_eq_getElem hi) (by rw [k1])
    rw [k2] at g1
    have h7 := word (ctr_low d.m (pulls_low d hd).1 d.two _ (side_lt d t)).2.2 g1
    exact ⟨t, i, 0, _, h7 ▸ g1, by simp [Exec.tcgen05, g1], proxy_own g1 (by simp), .inl ⟨.inl rfl, draw_early hi hp (by have := (pulls_low d hd).2; omega)⟩⟩

/-- **The counters by which tasks are taken are used in order.** `H` says who touches the head of the buffer (`use_head`). -/
theorem neat_taken (U : W.X.Each Uses) (O : Opened W) (H : ∀ {e : W.E} {o : Nat}, W.Mine e → W.H.IsMemOp e → o < 37632 → W.H.In e (buf k o) → HeadUse W e k.r o) : NeatBuf W 28 60 := fun n h1 h2 => by
  refine ⟨fun {e} hm hmo hl => (U k.κ W.set ⟨e, hm⟩).words hm hmo W.set.gpu (by unfold At.words; omega) hl, fun {a b} ha hb ne wa mb la lb _ => ?_⟩
  obtain ⟨t, i, j, x, a1, a2, a3, a4⟩ := taken_use la h1 h2 (H ha (.inr wa) (by omega) la)
  obtain ⟨u, i', j', y, b1, b2, b3, b4⟩ := taken_use lb h1 h2 (H hb mb (by omega) lb)
  have ad : W.H.address a = W.H.address b := by simp [Exec.address, a1, b1, Ev.fp]
  rcases a4 with ⟨a4, a5⟩ | ⟨rfl, a5⟩ <;> rcases b4 with ⟨b4, b5⟩ | ⟨rfl, b5⟩
  · exact .inl (strong_two a1 b1 a4 b4).atomic
  · exact .inr (.inl (W.ha.base_cause (grid_cross U O.begins a1 b1 a5 b5 a2 b2) a3 b3 ad))
  · exact .inr (.inr (.inl (W.ha.base_cause (grid_cross U O.begins b1 a1 b5 a5 b2 a2) b3 a3 ad.symm)))
  · exact .inr (.inr (.inr ⟨by simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, a1, Op.writes, Op.reads], by simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, b1, Op.writes, Op.reads], by rw [fp_word W.set.gpu a1, fp_word W.set.gpu b1], by simp [Exec.wv, Exec.acc?, a1, b1], by simp [Exec.wv, Exec.acc?, a1]⟩))
end World
end Lachesis.MegaMoeEightGpus
