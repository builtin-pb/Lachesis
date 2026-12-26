import Kernels.MegaMoe.Short5

/-! # How often a poll turns -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- The marks by mark's thread and turn that a poll has behind it: of the mark that it reads, and those before it. -/
def MarksBehind (W : World k d C) (Q : Nat) (t : Thread k) (i : Nat) (κ : Thread k × Fin Q) : Prop :=
  ∃ m w b, W.MarkAt b w κ.1 m ∧ cnt (W.st κ.1) 4918 m = κ.2.val ∧ ∃ e w0 l b' n, W.PollAt b' e t i n ∧ W.H.rf w0 l e ∧ ¬W.H.IsInit w0 ∧ (w = w0 ∨ W.H.co w w0)

theorem mark_one {b b' m : Nat} {w w' : W.E} {u : Thread k} (h : W.MarkAt b w u m) (h' : W.MarkAt b' w' u m) : w = w' := by
  obtain ⟨hpc, x, n, h⟩ := h
  obtain ⟨-, x', n', h'⟩ := h'
  obtain ⟨-, _, _, _, z, -, q, -⟩ := mark_ev h (by simp) hpc
  obtain ⟨rc, hr, q⟩ := Option.bind_eq_some_iff.1 q
  exact own_one hr q h h'
theorem mark_same {m m' : Nat} {u : Thread k} (h : W.pc u m = 4918) (h' : W.pc u m' = 4918) (hc : cnt (W.st u) 4918 m = cnt (W.st u) 4918 m') : m = m' := by
  have key : ∀ {a b}, a < b → W.pc u a = 4918 → cnt (W.st u) 4918 a < cnt (W.st u) 4918 b := fun {a b} hab ha => by
    have h1 := (W.way u).cnt_mono (K := 4918) (show a + 1 ≤ b from hab)
    have h2 : cnt (W.st u) 4918 (a + 1) = cnt (W.st u) 4918 a + 1 := by simp only [cnt]; rw [ite_eq_left ha]
    omega
  rcases Nat.lt_trichotomy m m' with g | g | g
  · have := key g h; omega
  · exact g
  · have := key g h'; omega

/-- **With each turn a poll has more marks behind it.** -/
theorem poll_turn (P : ∀ t i, W.Past t i) {Q : Nat} (hQ : ∀ (u : Thread k), ∀ m ≤ (W.runs u).length, cnt (W.st u) 4918 m < Q) {t : Thread k} {i j : Nat} (b1 : j ≤ i) (b2 : i + 1 < (W.runs t).length) (b3 : W.pc t j = 1483) (b4 : W.pc t i = 1492) (b5 : W.pc t (i + 1) = 1483)
    (b6 : ∀ m, j < m → m ≤ i → within [(1484, 1494)] (W.pc t m) = true) :
    (∀ κ, W.MarksBehind Q t j κ → W.MarksBehind Q t (i + 1) κ) ∧ ∃ κ, W.MarksBehind Q t (i + 1) κ ∧ ¬W.MarksBehind Q t j κ := by
  have T := W.way t
  have hji : j < i := Nat.lt_of_le_of_ne b1 fun h => by rw [h, b4] at b3; cases b3
  obtain ⟨e, n, c, y, h1, h2, -, h4⟩ := poll_ev (by omega) (P t _) b3
  obtain ⟨e', n', c', y', h1', h2', h3', -⟩ := poll_ev b2 (P t _) b5
  have out : ∀ m, j < m → m ≤ i → 1484 ≤ W.pc t m ∧ W.pc t m < 1494 := fun m m1 m2 => by simpa [within, ble_dec, blt_dec] using b6 m m1 m2
  have k1 : W.ρ t (i + 1) 11140 = W.ρ t j 11140 := T.hold_ans (K := 1380) (k := 0) (by decide) (by decide) (by omega) b2.le fun m m1 m2 m3 => by
    have m3 : W.pc t m = 1380 := m3
    rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
    · have := out m m1 (by omega); omega
    · omega
  have k2 : W.ρ t i 11964 = W.ρ t (j + 1) 11964 := T.hold_ans (K := 1483) (k := 0) (by decide) (by decide) hji (by omega) fun m m1 m2 m3 => by
    have m3 : W.pc t m = 1483 := m3
    have := out m m1 m2.le; omega
  have k3 := edge_far W (by omega) b4 b5 rfl line1483.2.2.2.1 (by decide)
  simp only [Term.eval, op_mov] at k3
  rw [k3, k2, h4, Nat.mod_mod] at h3'
  rw [k1] at h1'
  have hb := Nat.mod_lt (W.ρ t j 11140) (show 0 < 88 by decide)
  generalize W.ρ t j 11140 % 88 = b at *
  have p1 : W.PollAt b e t j n := ⟨b3, c, h1⟩
  have p2 : W.PollAt b e' t (i + 1) n' := ⟨b5, c', h1'⟩
  -- the one read of a record
  have one : ∀ {b0 n0} {e0 : W.E}, W.PollAt b0 e0 t j n0 → e0 = e := fun ⟨_, _, q⟩ => own_one (List.getElem?_eq_getElem (by omega)) h2 q h1
  obtain ⟨w', u', m', g1, g2, g3⟩ : ∃ w' u' m', W.MarkAt b w' u' m' ∧ ¬W.H.IsInit w' ∧ ∀ l, W.H.In e' l → W.H.rf w' l e' := by
    refine (poll_src hb p2).resolve_left fun ⟨z1, z2⟩ => ?_
    rcases poll_src hb p1 with ⟨z3, -⟩ | ⟨w, u, m, g1, g2, g3⟩
    · exact h3' (z1.trans z3.symm)
    · obtain ⟨-, h64, -⟩ := buf_room W
      obtain ⟨l0, k3, -⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).2 0 (by decide)
      have hl0 : l0 ∈ W.marks b := List.mem_of_getElem? k3
      obtain ⟨w0, hw0⟩ := W.ha.wf.rf_total e' l0 (read_facts h1').2.1 ((poll_in p2 l0).2 hl0)
      have hi0 := z2 _ _ hw0
      have q1 := g3 l0 ((poll_in p1 l0).2 hl0)
      refine no_back p1 p2 (by omega) g1 q1 hw0 (W.ha.wf.co_init _ _ hi0 (W.ha.wf.rf_wf _ _ _ q1).1 ⟨l0, (W.ha.wf.rf_wf _ _ _ hw0).2.2.1, (mark_in g1 l0).2 hl0⟩ fun h => g2 (h ▸ hi0))
  have hm' : m' < (W.runs u').length := by
    obtain ⟨-, _, _, q⟩ := id g1
    obtain ⟨_, _, _, q0, q1, -⟩ := own_pos q
    cases q0; exact (List.getElem?_eq_some_iff.1 q1).1
  have hne : ∃ l0, l0 ∈ W.marks b := by
    obtain ⟨-, h64, -⟩ := buf_room W
    obtain ⟨l0, k3, -⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)).2 0 (by decide)
    exact ⟨l0, List.mem_of_getElem? k3⟩
  obtain ⟨l0, hl0⟩ := hne
  have r2 := g3 l0 ((poll_in p2 l0).2 hl0)
  -- a write that the first read has behind it, comes before the second's
  have before : ∀ {w1 w0 : W.E} {l b1 b' n0 u1 m1} {e0 : W.E}, W.MarkAt b1 w1 u1 m1 → W.PollAt b' e0 t j n0 → W.H.rf w0 l e0 → ¬W.H.IsInit w0 → (w1 = w0 ∨ W.H.co w1 w0) → W.H.co w1 w' := fun {w1 w0 l b1 b' n0 u1 m1 e0} q1 q2 q3 q4 q5 => by
    obtain rfl := one q2
    rcases poll_src hb p1 with ⟨-, z⟩ | ⟨w, u, m, s1, s2, s3⟩
    · exact (q4 (z _ _ q3)).elim
    obtain rfl := W.ha.wf.rf_unique _ _ _ _ q3 (s3 l (W.ha.wf.rf_wf _ _ _ q3).2.2.2)
    have r1 := s3 l0 ((poll_in p1 l0).2 hl0)
    have hne : w0 ≠ w' := by
      rintro rfl
      obtain ⟨-, x, v, g⟩ := id g1
      obtain ⟨-, v', v1, v2⟩ := atom_wv g
      exact h3' (by rw [poll_value hb p2 g1 g3 v2 v1, poll_value hb p1 s1 s3 v2 v1])
    have hco : W.H.co w0 w' := (W.ha.wf.co_total _ _ (W.ha.wf.rf_wf _ _ _ r1).1 (W.ha.wf.rf_wf _ _ _ r2).1 ⟨l0, (mark_in s1 l0).2 hl0, (mark_in g1 l0).2 hl0⟩ hne).resolve_right fun h => no_back p1 p2 (by omega) s1 r1 r2 h
    rcases q5 with rfl | q5
    · exact hco
    · obtain ⟨-, -, l1, t1, t2⟩ := W.ha.wf.co_wf _ _ q5
      exact W.ha.wf.co_trans _ _ _ q5 hco ⟨l1, t1, (mark_in g1 l1).2 ((mark_in s1 l1).1 t2)⟩
  refine ⟨fun κ ⟨m1, w1, b1, q1, q2, e0, w0, l, b', n0, q3, q4, q5, q6⟩ => ⟨m1, w1, b1, q1, q2, e', w', l0, b, n', p2, r2, g2, .inr (before q1 q3 q4 q5 q6)⟩,
    ⟨u', ⟨_, hQ u' m' hm'.le⟩⟩, ⟨m', w', b, g1, rfl, e', w', l0, b, n', p2, r2, g2, .inl rfl⟩, fun ⟨m1, w1, b1, q1, q2, e0, w0, l, b', n0, q3, q4, q5, q6⟩ => ?_⟩
  obtain rfl := mark_same q1.1 g1.1 q2
  obtain rfl := mark_one q1 g1
  exact W.ha.wf.co_irrefl _ (before q1 q3 q4 q5 q6)

/-- **The visits of the poll's head**: at each step of the loader's no more than there are marks at all. -/
theorem polls (P : ∀ t i, W.Past t i) {Q : Nat} (hQ : ∀ (u : Thread k), ∀ m ≤ (W.runs u).length, cnt (W.st u) 4918 m < Q) (t : Thread k) : cnt (W.st t) 1483 (W.runs t).length ≤ (Fintype.card (Thread k × Fin Q) + 1) * cnt (W.st t) 1482 (W.runs t).length := by
  classical
  have ok := line1483.2.2.2.2
  unfold loneOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := ok
  refine (W.way t).turns h1 h2 ⟨h3, h4, h5, h6, h7⟩ (fun i => (Finset.univ.filter (W.MarksBehind Q t i)).card) (fun i _ _ => Nat.lt_succ_of_le (Finset.card_le_univ _)) (fun {i j} b1 b2 b3 b4 b5 b6 => ?_) le_rfl
  obtain ⟨g1, κ, g2, g3⟩ := poll_turn P hQ b1 b2 b3 b4 b5 b6
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun κ h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact g1 κ h) |>.2 ⟨κ, by simpa using g2, by simpa using g3⟩)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.polls
