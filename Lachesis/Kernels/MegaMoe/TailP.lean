import Kernels.MegaMoe.TailR

/-! # The two ways to a round's stores -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The numbers of the block at 5582 are its own. -/
theorem own5582 : ((List.range len).all fun p => match cutOf p with | none => true | some B => Nat.beq p 5582 || Nat.ble B.hi 161952 || Nat.ble 162019 B.lo) = true := by decide +kernel
theorem only5582 {p v : Nat} (hp : p < len) (hv : 161952 ≤ v ∧ v < 162019) (h : ownBy p v = true) : p = 5582 := by
  have h1 := List.all_eq_true.1 own5582 p (List.mem_range.2 hp)
  unfold ownBy at h
  split at h
  · rename_i B hB
    rw [hB] at h1
    simp only [own, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at h h1
    omega
  · cases h

/-- **A round with a row**: line 5509 is passed at record `i0`, and those after it follow one another up to record `i`. -/
structure RowWay (W : World k d C) (t : Thread k) (i0 i : Nat) : Prop where
  first : ∀ j ≤ 77, i0 + j ≤ i → W.pc t (i0 + j) = 5509 + j
  second : ∀ j ≤ 184, i0 + 78 + j ≤ i → W.pc t (i0 + 78 + j) = 5620 + j
  third : ∀ j ≤ 65, i0 + 263 + j ≤ i → W.pc t (i0 + 263 + j) = 5806 + j
/-- A round without: line 5479 is passed at record `i0`. -/
structure NoWay (W : World k d C) (t : Thread k) (i0 i : Nat) : Prop where
  test : W.pc t i0 = 5479
  first : ∀ j ≤ 64, i0 + 1 + j ≤ i → W.pc t (i0 + 1 + j) = 5514 + j
  third : ∀ j ≤ 65, i0 + 66 + j ≤ i → W.pc t (i0 + 66 + j) = 5806 + j

namespace World
/-- Back over a block to its head, and to where that is reached from. -/
theorem block_from {t : Thread k} {i p q : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h : headOf p = q) (h0 : 0 < q) (hqp : q ≤ p) (hc : (cutOf q).isSome) : ∃ m, i = m + 1 + (p - q) ∧ (∀ j ≤ p - q, W.pc t (m + 1 + j) = q + j) ∧ W.pc t m ∈ predT q := by
  have T := W.way t
  obtain ⟨h1, h2⟩ := T.stretch hi hp hl
  rw [h] at h1 h2
  have h3 : W.pc t (i - (p - q)) = p - (p - q) := h2 _ le_rfl
  obtain ⟨m, hm⟩ : ∃ m, i - (p - q) = m + 1 := by
    cases h4 : i - (p - q) with
    | zero => rw [h4] at h3; have h5 : W.pc t 0 = 0 := T.pc0; omega
    | succ m => exact ⟨m, rfl⟩
  refine ⟨m, by omega, fun j hj => ?_, came_from W (by omega) (by rw [← hm, h3]; omega) (by omega) hc⟩
  have h5 : W.pc t (i - (p - q - j)) = p - (p - q - j) := h2 _ (by omega)
  rw [show i - (p - q - j) = m + 1 + j by omega] at h5; omega

theorem row_at {t : Thread k} {m : Nat} (hm : m < (W.runs t).length) (hp : W.Past t m) (h : W.pc t m = 5804) : ∃ i0, m = i0 + 262 ∧ RowWay W t i0 m := by
  obtain ⟨a1, a2, a3, -, a5, -⟩ := tail_heads
  obtain ⟨c1, c2, c3, -⟩ := late_heads
  obtain ⟨m1, b1, b2, b3⟩ := block_from hm.le h (by decide) a1 (by decide) (by decide) (by decide +kernel)
  rw [late_heads.2.2.2.2.1] at b3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b3
  have b3 := b3.resolve_right fun h => (late_done m1 (by omega) (hp.mono (by omega))).2.2 (by omega)
  obtain ⟨m2, d1, d2, d3⟩ := block_from (by omega) b3 (by decide) a2 (by decide) (by decide) (by decide +kernel)
  rw [c3] at d3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at d3
  have d3 := d3.resolve_right (late_is (W := W) (t := t) (i := m2) (by omega) (hp.mono (by omega))).no5805
  obtain ⟨m3, e1, e2, e3⟩ := block_from (by omega) d3 (by decide) a3 (by decide) (by decide) (by decide +kernel)
  rw [c2] at e3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e3
  have e3 : W.pc t m3 = 5513 := e3.resolve_left fun h => by
    have g1 : W.ρ t (m3 + 1) 161697 = 1 := edge_far W (by omega) h (e2 0 (by omega)) rfl late_edgeB.1.1 rfl
    have g2 := e2 64 (by omega)
    have g3 := e2 65 (by omega)
    have g4 := (took_br (show m3 + 1 + 64 < _ by omega) g2 late_br.1.1 late_br.1.2).2 (by rw [show m3 + 1 + 64 + 1 = m3 + 1 + 65 by omega, g3]; decide)
    have g5 := (at_head W (i := m3 + 1 + 64) (by omega) g2 (by decide) tail_heads.2.2.2.1 (by decide)).2 161697 (.inl (by decide))
    rw [show m3 + 1 + 64 - (5514 + 64 - 5514) = m3 + 1 by omega, g1] at g5
    simp only [Term.eval, g5] at g4; exact absurd g4 (by decide)
  obtain ⟨m4, f1, f2, -⟩ := block_from (by omega) e3 (by decide) a5 (by decide) (by decide) (by decide +kernel)
  refine ⟨m4 + 1, by omega, fun j hj hle => ?_, fun j hj hle => ?_, fun j hj hle => by omega⟩
  · rcases Nat.lt_or_ge j 5 with h1 | h1
    · exact f2 j (by omega)
    · rcases Nat.lt_or_ge j 73 with h2 | h2
      · have := e2 (j - 5) (by omega); rw [show m3 + 1 + (j - 5) = m4 + 1 + j by omega] at this; omega
      · have := d2 (j - 73) (by omega); rw [show m2 + 1 + (j - 73) = m4 + 1 + j by omega] at this; omega
  · have := b2 j (by omega); rw [show m1 + 1 + j = m4 + 1 + 78 + j by omega] at this; omega

theorem noRow_at {t : Thread k} {m : Nat} (hm : m < (W.runs t).length) (h : W.pc t m = 5578) (h' : W.pc t (m + 1) = 5806) : ∃ i0, m = i0 + 65 ∧ NoWay W t i0 m := by
  obtain ⟨m3, e1, e2, e3⟩ := block_from hm.le h (by decide) tail_heads.2.2.2.1 (by decide) (by decide) (by decide +kernel)
  rw [late_heads.2.1] at e3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e3
  have e3 : W.pc t m3 = 5479 := e3.resolve_right fun h1 => by
    have g1 : W.ρ t (m3 + 1) 161697 = 0 := edge_far W (by omega) h1 (e2 0 (by omega)) rfl late_edgeB.1.2 rfl
    have g4 := (took_br hm h late_br.1.1 late_br.1.2).1 (by rw [h']; decide)
    have g5 := (at_head W hm.le h (by decide) tail_heads.2.2.2.1 (by decide)).2 161697 (.inl (by decide))
    rw [show m - (5578 - 5514) = m3 + 1 by omega, g1] at g5
    exact g4 g5
  exact ⟨m3, by omega, e3, fun j hj hle => e2 j (by omega), fun j hj hle => by omega⟩

/-- **The way to a store.** -/
theorem way_to {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ outLs) : (∃ i0, i0 + 263 + (W.pc t i - 5806) = i ∧ RowWay W t i0 i) ∨ ∃ i0, i0 + 66 + (W.pc t i - 5806) = i ∧ NoWay W t i0 i := by
  obtain ⟨-, -, -, -, -, a6, a7⟩ := tail_heads
  have hr := (by decide : ∀ p ∈ outLs, 5806 < p ∧ p ≤ 5871) _ hc
  have h1 := List.all_eq_true.1 a6 _ hc
  rw [Nat.beq_eq] at h1
  obtain ⟨m, b1, b2, b3⟩ := block_from hi.le rfl (by unfold len; omega) h1 (by decide) hr.1.le (by decide +kernel)
  rw [a7] at b3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b3
  rcases b3 with h | h
  · obtain ⟨i0, c1, c2⟩ := noRow_at (by omega) h (b2 0 (by omega))
    refine .inr ⟨i0, by omega, c2.test, fun j hj hle => ?_, fun j hj hle => ?_⟩
    · exact c2.first j hj (by omega)
    · have := b2 j (by omega); rwa [show m + 1 + j = i0 + 66 + j by omega] at this
  · obtain ⟨i0, c1, c2⟩ := row_at (by omega) (hp.mono (by omega)) h
    refine .inl ⟨i0, by omega, fun j hj hle => c2.first j hj (by omega), fun j hj hle => c2.second j hj (by omega), fun j hj hle => ?_⟩
    have := b2 j (by omega); rwa [show m + 1 + j = i0 + 263 + j by omega] at this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.way_to
