import Kernels.GemmListener.TmemPaths

/-! # When the work on a cell is over -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n p q r s v v' : Nat} {x x' x0 : Entry} {y y' : Ev Loc} {e e' a b f f' i0 : E} {z : Loc} {rc : Rec} {c' : AsyncOp} {b0 : Access Loc Nat .unit} {b1 : Access Loc E .unit}

/-- A step of the products comes after all that its thread did before the step's fence. -/
theorem open_mma (R : W.Right) (D : W.Do t i x 0 (.issue c') i0) (hc : c'.tcgen05 = true) {s a' q0 : Nat} {acc : Bool} (hx : x.act = .mma s a' acc q0) (D' : W.Do t i' x' j' y' b) (hy : tcEv y' = false) (hlt : x'.v < x.v ∨ x'.v = x.v ∧ x'.j < x.j) : W.H.BasePath b i0 := by
  obtain ⟨hw, hr, -, v, hv, j, hj, hq, hp, -, -⟩ := at_mma (R.mem D).1 hx
  obtain ⟨-, -, h⟩ := in_mult (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw hr hv
  obtain ⟨⟨m, hm⟩, -⟩ := h j hj
  obtain ⟨n, f, F⟩ := D.fence R hm rfl rfl (lt_line hp.1.symm hp.2.1.symm (by simp only; omega))
  exact after R D' F D (by unfold Entry.lt; simp only; omega) (lt_line hp.1.symm hp.2.1.symm (by simp only; omega)) hy hc

/-- A load comes after all that its thread did before the fence behind the square's wait. -/
theorem open_load (R : W.Right) (D : W.Do t i x 0 (.issue .tcLd) i0) {n0 : Nat} (hx : x.act = .tcld n0) (D' : W.Do t i' x' j' y' b) (hy : tcEv y' = false) (hlt : x'.v < x.v ∨ x'.v = x.v ∧ x'.j = 0 ∧ x'.i ≤ 1423) : W.H.BasePath b i0 := by
  obtain ⟨hw, v, hv, q, hq, hp, -⟩ := at_tcld (R.mem D).1 hx
  obtain ⟨-, ⟨m, hm⟩, -⟩ := in_store (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw hv
  obtain ⟨n, f, F⟩ := D.fence R hm rfl rfl (lt_line hp.1.symm hp.2.1.symm (by simp only; omega))
  exact after R D' F D (by unfold Entry.lt; simp only; omega) (lt_line hp.1.symm hp.2.1.symm (by simp only; omega)) hy rfl

/-- A thread that stores is done with the loads of square `v`: its fence there. -/
structure Fenced (W : World k d E) (u : Thread k) (v : Nat) (f : E) : Prop where
  ex : ∃ i x, W.Do u i x 0 (.fence .tcBefore) f ∧ x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1759
  hw : 4 ≤ wp u
  hv : v < W.sq (clu u)

theorem load_rep (R : W.Right) (F : W.Fenced t v f) (U : W.Unit t i x rc n .tcLd b0 i0 e b1) {n0 : Nat} (hx : x.act = .tcld n0) (hv : x.v = v + 1) (ho : b1.op.obj = false) : W.H.BaseCause e f := by
  obtain ⟨⟨i1, xf, F, h1, h2, h3⟩, hw, hvs⟩ := F
  obtain ⟨-, v', -, -, -, hp, -⟩ := at_tcld (R.mem U.doo).1 hx
  obtain ⟨-, -, ⟨m, hm⟩, -⟩ := in_store (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw hvs
  obtain ⟨i2, s, _, rfl, S⟩ := F.earlier R (j' := 2) (S := (· = .asyncWait (.tc false))) hm (fun h => by cases h) (lt_line h1.symm h2.symm (by simp only; omega)) fun h0 hf h => by
    cases h with
    | tcwait => exact ⟨0, _, rfl, rfl⟩
    | bad => simp [StepOut.fails] at hf
    | loose hp ha => simp at ha
  obtain ⟨s', h4, h5⟩ := Issued.wait_before (w := false) (x := e) (i := i0) ⟨by simp [issueOf, U.ev], by simp [asyncOp, U.issue]⟩ (by simp [Exec.obj, acc?, U.ev, ho]) S.ev F.ev (do_po R U.doo S (.inl (lt_line hv (by simp only; omega) (by simp only; omega)))) (do_po R S F (.inl (lt_line h1.symm h2.symm (by simp only; omega))))
  exact h4.reach.path h5

/-- The sums of square `v` are there when a thread of the block comes back from its wait in that square, or in a later one of the same accumulator. -/
theorem sum_heard (R : W.Right) (U : W.Unit t i x rc n c' b0 i0 e b1) (hc : c'.committed = true) (ho : b1.op.obj = false) {s a' q0 : Nat} {acc : Bool} (hx : x.act = .mma s a' acc q0) (hv : x.v = v + 1)
    (D : W.Do u i' x' j' y' e') (hw : 4 ≤ wp u) (hu : fst k u.1 = t.1) (hvs : v' < W.sq (clu u)) (hle : v ≤ v') (h4 : v % 4 = v' % 4) (hx' : x'.v = v' + 1 ∧ (0 < x'.j ∨ 1423 < x'.i)) :
    ∃ n x0 q b, W.Do u n x0 1 (.acc b) q ∧ (x0.v = v' + 1 ∧ x0.j = 0 ∧ x0.i = 1423) ∧ tcEv (.acc b) = false ∧ W.H.BaseCause e q := by
  obtain ⟨n1, x0, q, b, Q, h1, h2, h3⟩ := summed R D hw hvs hx'
  obtain ⟨u', n2, xc, ic, a, h5, h6, h7, h8, C, ⟨up, vv, ha⟩, hp⟩ := h3 v hle h4
  obtain ⟨hw', -, hl, v2, hv2, j2, hj2, -, hp2, -⟩ := at_mma (R.mem U.doo).1 hx
  have hl := (R.mem U.doo).2 hl
  obtain rfl : u' = t := thread_ext (h5.trans hu) (h6.trans hw'.symm) (by rw [h7, hl, el, hw', Fin.ext (h5.trans hu)])
  refine ⟨n1, x0, q, b, Q, h1, h2, (CompletedBy.reach (Issued.reported (a := c') (i := i0) (j := ic) ⟨by simp [issueOf, U.ev], by simp [asyncOp, U.issue]⟩ (by simp [Exec.obj, acc?, U.ev, ho]) hc (do_po R U.doo C (.inl (.inr ⟨by omega, .inl (by omega)⟩))) (by simp [asyncOp, C.ev]) (by simp [issueOf, ha]))).path hp⟩

theorem sum_rep (R : W.Right) (F : W.Fenced u v f) (hu : fst k u.1 = t.1) (U : W.Unit t i x rc n c' b0 i0 e b1) (hc : c'.committed = true) (ho : b1.op.obj = false) {s a' q0 : Nat} {acc : Bool} (hx : x.act = .mma s a' acc q0) (hv : x.v = v + 1) : W.H.BaseCause e f := by
  obtain ⟨⟨i1, xf, F, h1, h2, h3⟩, hw, hvs⟩ := F
  obtain ⟨n1, x0, q, b, Q, h4, h5, h6⟩ := sum_heard R U hc ho hx hv F hw hu hvs le_rfl rfl ⟨h1, .inr (by omega)⟩
  obtain ⟨-, ⟨m, hm⟩, -⟩ := in_store (k := k) (c := u.1) (l := ln u) (W := el u) (a := W.ans (clu u)) hw hvs
  obtain ⟨n, f', F'⟩ := F.fence R hm rfl rfl (lt_line h1.symm h2.symm (by simp only; omega))
  exact h6.path (after R Q F' F (lt_line h4.1 h4.2.1 (by simp only; omega)) (lt_line h1.symm h2.symm (by simp only; omega)) h5 rfl)

/-- From the arrival of a thread that stores back to its fence. -/
theorem fenced (R : W.Right) {b : Access Loc Empty .thread} (A : W.Do u i x 0 (.acc b) a) (hw : 4 ≤ wp u) (hx : x.v = v + 1 ∧ x.j = 0 ∧ x.i = 1762) (hv : v < W.sq (clu u)) : ∃ n x' f, W.Do u n x' 0 (.fence .tcBefore) f ∧ x'.lt x ∧ W.Fenced u v f := by
  obtain ⟨-, -, -, ⟨m, hm⟩, -⟩ := in_store (k := k) (c := u.1) (l := ln u) (W := el u) (a := W.ans (clu u)) hw hv
  obtain ⟨n, f, F⟩ := A.fence R hm rfl rfl (lt_line hx.1.symm hx.2.1.symm (by simp only; omega))
  exact ⟨n, _, f, F, lt_line hx.1.symm hx.2.1.symm (by simp only; omega), ⟨n, _, F, rfl, rfl, rfl⟩, hw, hv⟩

/-- **Before the next sums** in an accumulator its loads are over, in both blocks. -/
theorem to_mma (R : W.Right) (D : W.Do t i x 0 (.issue c') i0) (hc : c'.tcgen05 = true) {s a' q0 : Nat} {acc : Bool} (hx : x.act = .mma s a' acc q0) (hxv : x.v = v' + 1) (hu : fst k u.1 = t.1) (hw : 4 ≤ wp u) (hlt : v < v') (h4 : v % 4 = v' % 4) :
    ∃ f, W.Fenced u v f ∧ ∀ {e z}, W.H.In e z → W.H.space z = .tmem → W.H.Along e f i0 := by
  obtain ⟨hw', hr, -, v2, hv2, j, hj, hq, hp, -, -⟩ := at_mma (R.mem D).1 hx
  obtain rfl : v2 = v' := by omega
  obtain ⟨⟨m, hm⟩, -, h⟩ := in_mult (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw' hr hv2
  obtain ⟨⟨m', hm'⟩, -⟩ := h j hj
  obtain ⟨n, q, vq, Q⟩ := wait_there R D hm rfl rfl (by unfold Entry.lt; simp only; omega)
  rw [← h4] at Q
  obtain ⟨n1, xr, b, a, A, h1, h2, hO⟩ := read_over R (v := v) (m := v2 / 4) ⟨⟨t.1.isLt, hr, by omega⟩, t, n, _, 1, _, _, _, Q, rfl, hw', by simp, by simp only [↓reduceIte]; omega⟩ (by omega) Q hu hw
  obtain ⟨n2, xf, f, F, h3, hF⟩ := fenced R A hw h1 h2
  obtain ⟨n3, f', F'⟩ := D.fence R hm' rfl rfl (lt_line hp.1.symm hp.2.1.symm (by simp only; omega))
  refine ⟨f, hF, fun hl hz => (carried R F A h3 hO Q rfl F' (.inr ⟨rfl, .inl (by simp only; omega)⟩) hl hz).trans ?_⟩
  exact .single (.inl (.of (do_po R F' D (.inl (lt_line hp.1.symm hp.2.1.symm (by simp only; omega)))) (.inl (by rw [F'.tc, D.tc]; exact hc.symm)) (allocator_fence F'.ev)))

/-- **At the end** the first block's warp has waited for all loads of the pair, and has a fence behind that. -/
theorem to_end (R : W.Right) (D : W.Do t i x j y e) (hw' : wp t = 0) (hr : rk k t.1 % 2 = 0) (hx : x.v = W.sq (clu t) + 1 ∧ x.j = 0 ∧ 1079 < x.i) (hu : fst k u.1 = t.1) (hw : 4 ≤ wp u) (hv : v < W.sq (clu t)) :
    ∃ f, W.Fenced u v f ∧ ∃ n x' f', W.Do t n x' 0 (.fence .tcAfter) f' ∧ (x'.v = W.sq (clu t) + 1 ∧ x'.j = 0 ∧ x'.i = 1079) ∧ ∀ {e z}, W.H.In e z → W.H.space z = .tmem → W.H.Along e f f' := by
  obtain ⟨-, h, -, ⟨m', hm'⟩, -⟩ := in_end (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) hw'
  rw [ite_eq_left hr] at h
  obtain ⟨p, hp, h4⟩ : ∃ p < 4, (W.sq (clu t) + p) % 4 = v % 4 := ⟨(v % 4 + 4 - W.sq (clu t) % 4) % 4, by omega, by omega⟩
  obtain ⟨m, hm⟩ := h.1 p hp
  obtain ⟨n, q, vq, Q⟩ := wait_there R D hm rfl rfl (lt_line hx.1.symm hx.2.1.symm (by simp only; omega))
  rw [h4] at Q
  obtain ⟨n1, xr, b, a, A, h1, h2, hO⟩ := read_over R (v := v) (m := (W.sq (clu t) + p) / 4) ⟨⟨t.1.isLt, hr, by omega⟩, t, n, _, 1, _, _, _, Q, rfl, hw', by simp, by
    simp only; rw [ite_eq_right (by omega)]; exact ⟨p, hp, rfl, by omega⟩⟩ (by omega) Q hu hw
  obtain ⟨n2, xf, f, F, h3, hF⟩ := fenced R A hw h1 h2
  obtain ⟨n3, f', F'⟩ := D.fence R hm' rfl rfl (lt_line hx.1.symm hx.2.1.symm (by simp only; omega))
  exact ⟨f, hF, n3, _, f', F', ⟨rfl, rfl, rfl⟩, fun hl hz => carried R F A h3 hO Q rfl F' (lt_line rfl rfl (by simp only; omega)) hl hz⟩

theorem clu_oth (W : World k d E) (h : u.1.val = oth k t.1) : clu u = clu t := by
  unfold clu; rw [h]; exact bl_oth W.set t.1.isLt (by decide)

/-- **Before a block's cells are given back** its loads are over. -/
theorem to_free (R : W.Right) {b1 : Access Loc Empty .thread} (D : W.Do t i x j (.acc b1) b) (hx : x.act = .dealloc) (hb : tcEv (.acc b1) = true) (hu : u.1.val = t.1.val) (hw : 4 ≤ wp u) (hv : v < W.sq (clu t)) :
    ∃ f, W.Fenced u v f ∧ ∀ {e z}, W.H.In e z → W.H.space z = .tmem → W.H.Along e f b := by
  obtain ⟨hw', hp⟩ := at_dealloc (R.mem D).1 hx
  have last {n x' f'} (F : W.Do t n x' 0 (.fence .tcAfter) f') (h : x'.v = W.sq (clu t) + 1 ∧ x'.j = 0 ∧ x'.i = 1079) : ∀ e, W.H.Along e f' b := fun e =>
    .single (.inl (.of (do_po R F D (.inl (lt_line (h.1.trans hp.1.symm) (h.2.1.trans hp.2.1.symm) (by omega)))) (.inr (.inr (.inr (by simp [allocator, D.tc, hb, acc?, D.ev])))) (allocator_fence F.ev)))
  rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with hr | hr
  · obtain ⟨f, hF, n, x', f', F', h, ha⟩ := to_end R D hw' hr ⟨hp.1, hp.2.1, by omega⟩ (u := u) (by rw [hu]; exact fst_even W.set t.1.isLt hr) hw hv
    exact ⟨f, hF, fun hl hz => (ha hl hz).trans (last F' h _)⟩
  · obtain ⟨g, hg1, hg2, -⟩ := W.set.thread (w := 0) (l := 0) (oth_lt W.set t.1.isLt) (by decide) (by decide)
    have hc := clu_oth W hg1
    have hgr : rk k g.1 % 2 = 0 := by rw [hg1, oth_parity W.set t.1.isLt, hr]
    obtain ⟨n0, x0, q, v0, Q, h0, n1, xg, b, a, A, h1, hO⟩ := gone_ R D hw' ⟨hp.1, .inr (by omega)⟩ hg1 hg2
    rw [ite_eq_left hgr] at h1
    obtain ⟨f, hF, n, x', f', F', h, ha⟩ := to_end R A hg2 hgr ⟨by rw [hc]; exact h1.1, h1.2.1, by omega⟩ (u := u) (by rw [hu, hg1]; exact (oth_odd W.set t.1.isLt hr).symm) hw (by rw [hc]; exact hv)
    obtain ⟨-, -, -, -, ⟨m2, hm2⟩, -⟩ := in_end (k := k) (c := g.1) (l := ln g) (W := el g) (a := W.ans (clu g)) (V := W.sq (clu g)) hg2
    obtain ⟨-, -, -, ⟨m3, hm3⟩, -⟩ := in_end (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) hw'
    obtain ⟨n2, f2, F2⟩ := A.fence R hm2 rfl rfl (lt_line (by rw [hc]; exact h1.1.symm) h1.2.1.symm (by simp only; omega))
    obtain ⟨n3, f3, F3⟩ := D.fence R hm3 rfl rfl (lt_line hp.1.symm hp.2.1.symm (by simp only; omega))
    refine ⟨f, hF, fun hl hz => (ha hl hz).trans (.trans (.single (.inl (.of (do_po R F' F2 (.inl (lt_line h.1 h.2.1 (by simp only; omega)))) (.inl (by rw [F'.tc, F2.tc]; rfl)) (allocator_fence F'.ev)))) (.trans (carried R F2 A (lt_line (by rw [hc]; exact h1.1.symm) h1.2.1.symm (by simp only; omega)) hO Q rfl F3 (lt_line h0.1 h0.2.1 (by simp only; omega)) hl hz) (last F3 ⟨rfl, rfl, rfl⟩ _)))⟩
end World
end Lachesis.GemmListener
