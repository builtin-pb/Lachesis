import Kernels.GemmListener.QuarterSquares
import Kernels.GemmListener.AnswersEnd

/-! # Every number of the result has its square, and every square a cluster that makes it

A square is its own cluster's, unless that was cancelled: then the cluster that asked for it makes it.
-/

namespace Lachesis.GemmListener.Out
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t : Thread k} {i j n q r c v : Nat} {y : Ev Loc}

/-! ## A number's square -/

/-- The square of row `i` and column `j`: the cluster that it is named after; and the block of a cluster that makes the number, by its rank. -/
theorem placed (h : Setup k d) (hi : i < M k) (hj : j < N k) : ∃ q < k.nctas, bl k q 0 = q ∧
    ∀ {a : Nat → Nat} {v c : Nat}, c < k.nctas → corner k c a v = (cx k q, cy k q, 0) → rk k c = i / 128 % 2 + 2 * (j / 128 % 2) → ownRow k c a v = 128 * (i / 128) ∧ firstCol k c a v = 128 * (j / 128) := by
  have hg := h.host.grid; have hM := h.host.rows; have hN := h.host.columns
  let p : Nat × Nat := if turned k then (2 * (j / 256), 2 * (i / 256)) else (2 * (i / 256), 2 * (j / 256))
  have hp : p.1 < k.grid.1 ∧ p.2 < k.grid.2.1 ∧ 0 < k.grid.2.2 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
    simp only [p]; rw [hg]; unfold down across; split <;> simp only <;> omega
  obtain ⟨q, hq, e1, e2⟩ : ∃ q < k.nctas, cx k q = p.1 ∧ cy k q = p.2 := by
    have hq := linearIndex_lt (e := k.grid) (p := (p.1, p.2, 0)) hp.1 hp.2.1 hp.2.2.1
    have := (h.place hq).1
    rw [pos_linearIndex hp.1 hp.2.1] at this
    exact ⟨_, hq, (congrArg (·.1) this).symm, (congrArg (·.2.1) this).symm⟩
  have h0 : rk k q = 0 := by rw [(h.place hq).2.2.2, e1, e2]; omega
  refine ⟨q, hq, by have := h.bl_rk hq; rwa [h0] at this, fun {a v c} hc hr hk => ?_⟩
  rw [(h.place hc).2.2.2] at hk
  unfold ownRow firstCol down2 across2
  rw [hr, e1, e2]
  clear hr e1 e2 hp hg
  have : cx k c % 2 < 2 ∧ cy k c % 2 < 2 := by omega
  generalize cx k c % 2 = A at *; generalize cy k c % 2 = B at *
  by_cases ht : turned k <;> simp only [p, ht, ite_true, ite_false] <;> omega

/-! ## A square's cluster -/

theorem event_at (D : W.Done) (h : ownAt W.runs t i j n = some y) : ∃ e, W.H.ev e = .own t (t, i) j y := by
  obtain ⟨_, -, hcov, hn, -⟩ := D.whole
  obtain ⟨e, he⟩ := hcov (.own t i j n) (by simp [Prog.evAt, h])
  exact ⟨e, Prog.ev_own hn he h⟩

/-- What is not cancelled runs: the text's second line loads a field of the parameter. -/
theorem live (D : W.Done) (hC : (k.prog d).Complete W.runs) (hn : ∀ t' i, ¬(k.prog d).Cancels W.runs t' i (World.clu t)) : W.Live t := by
  obtain ⟨s, hr, hx | ⟨t', i, hc⟩⟩ := hC t
  swap; · exact (hn t' i (by rw [World.clu, ← W.set.clu_eq]; exact hc)).elim
  have c0 := W.set.code t (i := 0) rfl
  have c1 := W.set.code t (i := 1) rfl
  obtain ⟨r0, rs, e0, s1, v0, hr⟩ := run_cons hr hx c0
  obtain ⟨-, -, rfl⟩ := valid_alu c0 v0
  obtain ⟨r1, rs', e1, s2, v1, -⟩ := run_cons hr hx c1
  obtain ⟨_, _, _, rfl, -⟩ := valid_ld c1 v1
  obtain ⟨e, he⟩ := event_at D (t := t) (i := 1) (j := 0) (n := 0) (by rw [ownAt, e0, e1]; rfl)
  exact ⟨t, e, _, _, _, rfl, he⟩

/-- **Every square is made**, by its own cluster or by the one that cancelled it. -/
theorem made (R : W.Right) (D : W.Done) (hC : (k.prog d).Complete W.runs) (hq : q < k.nctas) (h0 : bl k q 0 = q) :
    ∃ L v, (∃ t : Thread k, World.clu t = L ∧ W.Live t) ∧ v < W.sq L ∧ ∀ u : Thread k, World.clu u = L → corner k u.1 (W.ans L) v = (cx k q, cy k q, 0) ∧ Real k (W.ans L) v := by
  let t : Thread k := (⟨q, hq⟩, ⟨0, by rw [W.set.nthreads]; decide⟩)
  have ht : World.clu t = q := h0
  by_cases hn : ∀ t' i, ¬(k.prog d).Cancels W.runs t' i (World.clu t)
  · refine ⟨q, 0, ⟨t, ht, live D hC hn⟩, (W.visits q).1, fun u hu => ⟨?_, .inl rfl⟩⟩
    obtain ⟨q', -, hc, -, -, h1, -⟩ := square W.set u.1.isLt (a := W.ans q) (v := 0) (.inl rfl)
    rw [hc, h1 rfl, show bl k u.1 0 = q from hu]
  · push Not at hn
    obtain ⟨t', i, r, j, ho, ha⟩ := hn
    obtain ⟨e, he⟩ := event_at D ho
    obtain ⟨i', v, -, D', -, -, hv⟩ := Ans.asks R he
    have hr := R.request D' rfl
    have ha : clcAnswer k.clusters r = some (some q) := by rw [ht] at ha; exact ha
    have hm : more r = true := by
      unfold clcAnswer at ha; simp only at ha
      split at ha; · cases ha
      split at ha; · cases ha
      rename_i h; simpa [more, clcSuccess] using h
    rw [hr] at ha hm
    have hv1 : v + 1 < W.sq (World.clu t') := by
      by_contra h
      have := (W.visits (World.clu t')).2.2
      rw [show W.sq (World.clu t') - 1 = v by omega, hm] at this; cases this
    refine ⟨_, v + 1, ⟨t', rfl, t', e, _, _, _, rfl, he⟩, hv1, fun u _ => ?_⟩
    have hR : Real k (W.ans (World.clu t')) (v + 1) := .inr ⟨q, ha⟩
    obtain ⟨q', -, hc, -, -, -, h1⟩ := square W.set u.1.isLt hR
    cases ha.symm.trans (h1 v rfl)
    exact ⟨hc, hR⟩

end Lachesis.GemmListener.Out
