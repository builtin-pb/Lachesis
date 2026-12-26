import Kernels.MegaMoeEightGpus.Bars

/-! # What crosses a named barrier -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **A returned wait has heard each thread of the barrier**, for every phase before. -/
theorem bar_heard {c m j : Nat} {b : Fin 16} {q : W.E} (hq : (barP W).wait ⟨c, b⟩ m q) (hj : j < m) {u : Thread k} (hu : u.1.val = c) (hw : wp u ∈ barW b) :
    ∃ (i : Nat) (v : Val) (a : W.E), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i ∈ barLs b ∧ cntL (barLs b) (W.st u) i = j ∧ W.H.ev a = .own u (u, i) 2 (bArr k c b v) ∧ W.H.Before a q ∧ W.H.Sync a q := by
  have hs : seatB b u < barN b := by
    have h2 : (barW b).idxOf (wp u) < (barW b).length := List.idxOf_lt_length_iff.2 hw
    have h3 : 32 * (barW b).length ≤ barN b := by unfold barW barN; split <;> split <;> simp_all
    have := ln_lt u
    unfold seatB; omega
  obtain ⟨a, ⟨u', i, v, h1, h2, h3, h4, h5, h6, h7, D⟩, h8, h9⟩ := ((bar_rules W).good W.ha q).wait hq |>.reached j hj (seatB b u) hs
  obtain rfl := seatB_inj (h3.trans hu.symm) h5 hw h7.symm
  obtain ⟨t, i', j', u0, v', a', rfl, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hq
  have hca : W.H.ctaOf a = (k.κ.val, c) := (W.he.own_cta D).trans (congrArg (Prod.mk _) h3)
  have hcq : W.H.ctaOf q = (k.κ.val, c) := (W.he.own_cta g8).trans (congrArg (Prod.mk _) g3)
  refine ⟨i, v, a, h1, h2, h4, h6.symm, D, h8, (h9 ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by unfold Exec.In; rw [fp_bar D, fp_bar g8], .inl (by rw [address_own D, address_own g8]; rfl)⟩⟩).2 (by simp [Exec.rel, Exec.acc?, D, Op.rel]) (by simp [Exec.acq, Exec.acc?, g8, Op.acq])⟩
  · simp [ScopeIncludes, scope?, acc?, D, Op.scope?, hca, hcq]
  · simp [ScopeIncludes, scope?, acc?, g8, Op.scope?, hca, hcq]
  · rw [proxy_own D (by simp), proxy_own g8 (by simp)]

/-- **What a thread did before a phase's arrival is before what another does after that phase's wait.** -/
theorem bar_cross {b : Fin 16} {t u : Thread k} {e1 e2 : W.E} {i1 j1 i2 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hc : u.1.val = t.1.val) (hu : wp u ∈ barW b) (ht : wp t ∈ barW b)
    (hn : W.pc u i1 ∉ barLs b) (hlt : cntL (barLs b) (W.st u) i1 < cntL (barLs b) (W.st t) i2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs b) (W.st t) i2 ≠ 0 by omega)
  obtain ⟨i', g1, u0, v0, a0, q, g2, g3, g4⟩ := bar_back h2 ht hn'
  obtain ⟨iu, v, a, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard g4 (show cntL (barLs b) (W.st u) i1 < n + 1 by omega) hc hu
  have hi : i1 < iu := by
    rcases Nat.lt_trichotomy i1 iu with h | h | h
    · exact h
    · subst h; exact absurd f3 hn
    · have := cntL_mono (L := barLs b) (st := W.st u) (show iu + 1 ≤ i1 from h)
      have f3 : (W.st u iu).pc ∈ barLs b := f3
      simp only [cntL, f3, ite_true] at this; omega
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, f5]
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, g3]
  have na : ¬W.H.IsRestrictedFence a := by simp [Exec.IsRestrictedFence, f5]
  have nq : ¬W.H.IsRestrictedFence q := by simp [Exec.IsRestrictedFence, g3]
  exact ((path h1 f5 (.inl hi) c1 ca).trans (Relation.TransGen.single (f7.edge na nq))).trans (path g3 h2 (.inl g1) cq c2)

/-- **Whoever is past its `n`-th meeting at a barrier has met all**: each thread of the barrier has come to its own `n`-th line there. -/
theorem bar_all {b : Fin 16} {t u : Thread k} {e : W.E} {i j n : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (hc : u.1.val = t.1.val) (hu : wp u ∈ barW b) (ht : wp t ∈ barW b) (hn : n < cntL (barLs b) (W.st t) i) :
    ∃ i' < (W.runs u).length, W.Past u i' ∧ W.pc u i' ∈ barLs b ∧ cntL (barLs b) (W.st u) i' = n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs b) (W.st t) i ≠ 0 by omega)
  obtain ⟨i', -, u0, v0, a0, q, -, -, g4⟩ := bar_back h ht hm
  obtain ⟨iu, v, a, f1, f2, f3, f4, -⟩ := bar_heard g4 (show n < m + 1 by omega) hc hu
  exact ⟨iu, f1, f2, f3, f4⟩
end World
end Lachesis.MegaMoeEightGpus
