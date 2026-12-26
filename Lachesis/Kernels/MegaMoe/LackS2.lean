import Kernels.MegaMoe.TaskD
import Kernels.MegaMoe.Slices

/-! # What a run that has stopped leaves in a word that many add to

Who halts at a poll of a word of the buffer is not answered by its last value. Before the farewell only adds of one kind come to such a word, and the last of them has come after all others: so the last value counts every one that was made. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Finset

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
open Classical in
/-- **The last value of a counted word**: one add is the last write of all its bytes, and what it leaves is the value for all adds. -/
theorem last_counted (S : W.Stopped) {fp : List Loc} {A : Finset W.E} (hC : W.H.CountedFp fp A) (only : ∀ {w l}, W.H.Writes w → l ∈ fp → W.H.In w l → W.H.IsInit w ∨ w ∈ A) (hA : A.Nonempty) {P : Finset W.E → Val → Prop}
    (h0 : ∀ a ∈ A, (∀ l w, W.H.rf w l a → W.H.IsInit w) → P ∅ (W.H.rv a)) (hstep : ∀ a ∈ A, ∀ B ⊆ A, a ∉ B → P B (W.H.rv a) → P (insert a B) (W.H.wv a)) :
    ∃ w ∈ A, W.H.fp w = fp ∧ P A (W.H.wv w) ∧ ∀ w' l, l ∈ fp → W.LastW w' l → w' = w := by
  have last : ∀ {w l}, l ∈ fp → W.LastW w l → w ∈ A ∧ ∀ a ∈ A, a = w ∨ W.H.co a w := fun {w l} hl hw => by
    have m1 : w ∈ A := (only hw.1 hl hw.2.1).resolve_left fun h => by
      obtain ⟨a, ha⟩ := hA
      have ha' := hC.rmw a ha
      exact hw.2.2 a ha'.2.1 ((hC.mem_fp ha).2 hl) (W.ha.wf.co_init w a h ha'.2.1 ⟨l, hw.2.1, (hC.mem_fp ha).2 hl⟩ fun e => ha'.2.2.2.1 (e ▸ h))
    refine ⟨m1, fun a ha => ?_⟩
    by_cases h : a = w
    · exact .inl h
    · exact .inr ((W.ha.wf.co_total a w (hC.rmw a ha).2.1 hw.1 ⟨l, (hC.mem_fp ha).2 hl, hw.2.1⟩ h).resolve_right (hw.2.2 a (hC.rmw a ha).2.1 ((hC.mem_fp ha).2 hl)))
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hC.ne
  obtain ⟨w, hw⟩ := S.last_ l0
  obtain ⟨m1, m2⟩ := last hl0 hw
  have irr : w ∉ A.filter (W.H.co · w) := fun h => W.ha.wf.co_irrefl w (mem_filter.1 h).2
  have all : insert w (A.filter (W.H.co · w)) = A := by
    ext a
    simp only [mem_insert, mem_filter]
    exact ⟨fun h => h.elim (fun h => h ▸ m1) (·.1), fun h => (m2 a h).imp_right fun h' => ⟨h, h'⟩⟩
  refine ⟨w, m1, (hC.rmw w m1).2.2.1, ?_, fun w' l hl hw' => ?_⟩
  · have := hstep w m1 _ (filter_subset ..) irr (hC.count W.ha (P := P) h0 (fun a ha h => hstep a ha _ (filter_subset ..) (fun h => W.ha.wf.co_irrefl a (mem_filter.1 h).2) h) w m1)
    rwa [all] at this
  · obtain ⟨m3, -⟩ := last hl hw'
    rcases m2 w' m3 with h | h
    · exact h
    · exact absurd h (hw'.2.2 w hw.1 ((hC.mem_fp m1).2 hl))

/-- A round's task is a job, with the slice that the same lane told. -/
theorem job_of {c n kd b : Nat} {u : Thread k} {iu : Nat} (h0 : Told8 W c n 0 kd u iu) (h4 : Told8 W c n 4 b u iu) : ∃ s, Job W c n kd b s := by
  have : ∃ s, Told8 W c n 3 s u iu := by
    obtain ⟨a1, a2, a3, a4, a5, a6, ⟨a7, -⟩ | ⟨a7, -⟩⟩ := h0
    · exact ⟨_, a1, a2, a3, a4, a5, a6, .inl ⟨a7, _, rfl, rfl⟩⟩
    · exact ⟨_, a1, a2, a3, a4, a5, a6, .inr ⟨a7, rfl⟩⟩
  obtain ⟨s, h3⟩ := this
  exact ⟨s, ⟨u, iu, h0⟩, ⟨u, iu, h4⟩, ⟨u, iu, h3⟩⟩

/-- **While a lane halts in a round that has a task, nobody is past the farewell.** -/
theorem halts_early {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hc : Con t) {c n kd0 b s : Nat} (hcc : ld c = ld t.1) (hn : rnd W t i ≤ n + 1) (hj : Job W c n kd0 b s) (hk : kd0 ≠ 0) {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc} (he : W.H.ev e = .own u (u, i2) j2 y) : ¬Aft W u i2 := fun ha => by
  have TN := W.told_lanes
  obtain ⟨K, p, s1, v, b0, w, i1, e1, x, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := job_tix TN hj hk
  have hs : kd0 = 1 ∧ s < 16 ∨ kd0 = 2 ∧ s < 8 := by
    rw [a7, a9]; unfold kd slice wd
    by_cases h1 : s1 ≤ 1310
    · simp only [h1, ite_true]; exact .inl ⟨trivial, by omega⟩
    · simp only [h1, ite_false]; exact .inr ⟨trivial, by omega⟩
  have hb : b < sumTo (rowsOf C (rows k)) 32 := by
    rw [a8]; exact Nat.div_lt_of_lt_mul a6
  obtain ⟨c', n', hj', all⟩ := over_all TN he ha hs hb
  obtain ⟨h1, rfl⟩ := job_once hj hj' hk
  obtain ⟨e', i', j', y', g1, -, g2⟩ := all t hc (hcc.symm.trans h1)
  have h3 := (W.way t).cnt_mono (K := (lp t).K) (show i' ≤ i by rcases h.last g1 with h | h <;> omega)
  unfold rnd at *; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.last_counted
#print axioms Lachesis.MegaMoe.World.halts_early
