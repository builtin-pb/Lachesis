import Kernels.MegaMoe.OwnLow

/-! # The uses of the last copy's slots are in order

A turn's copy is over for whoever has waited for it; a lane's loads are behind a proxy fence when the warp meets at the turn's end; and the next copy into the slot comes two turns later. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem ldLd_lines : (∀ x ∈ lastLd, 5626 < x.1 ∧ x.1 < 5800) ∧ line 5800 = (none, .fence (.proxy (.sp .shared))) ∧ line 5431 = (none, .fence (.proxy (.sp .shared))) ∧ headOf 5801 ≤ 5626 ∧ syncLs [5801] = true ∧ together 5801 = true ∧ Warp.succs 5430 (line 5430).1 (line 5430).2 = [5431] := by decide +kernel
theorem ldLd_head : ∀ x ∈ lastLd, headOf x.1 = 5620 := by decide +kernel

namespace LateUse
variable {c o : Nat} {wr wr' : Bool} {e e' : W.E} {t t' : Thread k} {i i' : Nat}

theorem writes (U : LateUse W c o wr e t i) : (W.H.Writes e ↔ wr = true) ∧ (W.H.Reads e ↔ wr = false) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, fp, v, h⟩ := h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, h, Op.writes, Op.reads, Op.mapR]
  · simp only [ite_true] at h
    obtain ⟨-, e0, b, -, M, r, h, -⟩ := h
    have hev := M.ev
    rcases b with ⟨fp, op⟩
    subst h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads]

/-- The line, and the event of the thread itself. -/
theorem own (U : LateUse W c o wr e t i) : 5454 ≤ W.pc t i ∧ W.pc t i < 5800 ∧ ∃ (e1 : W.E) (y : Ev Loc), W.H.ev e1 = .own t (t, i) 0 y ∧ W.H.tcgen05 e1 = false ∧ (e = e1 ∨ W.H.issueOf e = some e1) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨δ, -, hx⟩, fp, v, h⟩ := h
    have := ldLd_lines.1 _ hx
    exact ⟨by omega, by omega, e, _, h, by simp [Exec.tcgen05, h], .inl rfl⟩
  · simp only [ite_true] at h
    obtain ⟨h1, e0, b, h2, M, -⟩ := h
    exact ⟨by omega, by omega, e0, _, h2, M.plain, .inr (by simp [Exec.issueOf, M.ev])⟩

/-- Two uses of one place are of one warp and one slot. -/
theorem same (U : LateUse W c o wr e t i) (V : LateUse W c o wr' e' t' i') : Mate t t' ∧ trnL W t i % 2 = trnL W t' i' % 2 := by
  have h1 := U.low; have h2 := U.high; have h3 := V.low; have h4 := V.high; have h5 := U.warp; have h6 := V.warp
  have h7 := W.wp_lt t; have h8 := W.wp_lt t'
  unfold lastAt at *
  have h9 : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  have h10 : trnL W t' i' % 2 < 2 := Nat.mod_lt _ (by decide)
  have : trnL W t i % 2 = trnL W t' i' % 2 := by omega
  exact ⟨⟨Fin.ext (U.cta.trans V.cta.symm), by omega⟩, this⟩

/-- **A turn's copy is over for whoever waits for it.** -/
theorem heard (TN : Totals W N) (U : LateUse W c o true e t i) {q : W.E} (hq : (lastP W c (2 * (wp t - 8) + trnL W t i % 2)).wait () (trnL W t i / 2 + 1) q) : ∃ s j b, W.H.ev s = .unit j b ∧ W.H.CompletedBy e s ∧ W.H.BasePath s q := by
  have h := U.how
  simp only [ite_true] at h
  obtain ⟨hpc, e0, b, he0, M, r, hb, -⟩ := h
  have hw := U.warp; have hw' := W.wp_lt t
  have hs : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨z, L⟩ := last_rules TN (i := 2 * (wp t - 8) + trnL W t i % 2) (by omega) he0 (by omega) U.cta
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, hsy⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (show 1 < 1 + [4096].length by decide)
  obtain ⟨uq, jq, vq, k1, k2, k3, k4, k5, k6⟩ := hq
  have m : Mate t' t := ⟨Fin.ext (h1.trans U.cta.symm), by omega⟩
  rcases lastSeat hs with ⟨-, h, -⟩ | ⟨hpc', -, rfl, -⟩
  · cases h
  obtain ⟨rfl, rfl⟩ := late_lone m (.inl rfl) h3 U.lt h4 U.past hpc' hpc (by omega)
  obtain ⟨-, -, b0, -⟩ := last_events TN hpc he0
  rcases id hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
  · obtain rfl := b0 h6; rw [he0] at h6; cases h6
  obtain rfl := b0 h6
  exact ⟨a, _, _, h7, ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], .inl ⟨⟨i0, by simp [Exec.issueOf, M.ev], by simp [Exec.issueOf, h7]⟩, by simp [Exec.obj, Exec.acc?, h7, Access.signal, Op.obj, Upd.obj]⟩⟩, (hA.sync h1 k6 k1 hsy).2⟩

/-- A load comes behind its lane's wait for the turn's row. -/
theorem waited (TN : Totals W N) (V : LateUse W c o false e t i) : ∃ q, (lastP W c (2 * (wp t - 8) + trnL W t i % 2)).wait () (trnL W t i / 2 + 1) q ∧ W.H.BasePath q e := by
  have T := W.way t
  have h := V.how
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨δ, -, hx⟩, fp, v, he⟩ := h
  have hr := ldLd_lines.1 _ hx
  have hh := ldLd_head _ hx
  simp only at hr hh
  obtain ⟨a1, a2, -⟩ := T.at_ (q := 5626) V.lt.le rfl (T.pc_lt V.lt) (by change headOf (W.pc t i) ≤ _; rw [hh]; decide) hr.1
  change _ ≤ i at a1
  change W.pc t (i - (W.pc t i - 5626)) = 5626 at a2
  obtain ⟨x, hxe⟩ : ∃ x, x = i - (W.pc t i - 5626) := ⟨_, rfl⟩
  have hix : i = x + (W.pc t i - 5626) := by change W.pc t i - 5626 ≤ i at a1; omega
  rw [← hxe] at a2
  have hxl : x < i := by omega
  have b5 : W.Done t x := V.past x hxl
  have b4 := V.past.mono hxl.le
  have b3 := hxl.trans V.lt
  obtain ⟨u0, u1, hrec⟩ := last_wait b3 b4 a2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.runs t x 1 0 = some _)
  have e2 : trnL W t x = trnL W t i := T.cnt_same hxl.le fun m m1 m2 hm => by
    obtain ⟨y, rfl⟩ : ∃ y, m = x + y := ⟨m - x, by omega⟩
    obtain ⟨-, g3, -⟩ := T.at_ (q := 5626 + y) V.lt.le rfl (T.pc_lt V.lt) (by change headOf (W.pc t i) ≤ _; rw [hh]; omega) (by change _ < W.pc t i; omega)
    change W.pc t (i - (W.pc t i - (5626 + y))) = 5626 + y at g3
    rw [show i - (W.pc t i - (5626 + y)) = x + y by omega] at g3
    have hm : W.pc t (x + y) = 5801 := hm
    omega
  refine ⟨q, ⟨t, x, u1, V.cta, by have := V.warp; have : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide); omega, b3, a2, by rw [e2]; omega, ?_⟩, path hq he (.inl hxl) (tc_read hq) (tc_read he)⟩
  rw [hq, V.cta, e2]; rfl

/-- **The copy of a turn is before its loads, and before all of the slot's later turns.** -/
theorem copied (TN : Totals W N) (U : LateUse W c o true e t i) (V : LateUse W c o wr' e' t' i') (hne : e ≠ e') (h : trnL W t i < trnL W t' i' ∨ trnL W t i = trnL W t' i' ∧ wr' = false) : W.H.Cause e e' := by
  obtain ⟨m, hs⟩ := U.same V
  obtain ⟨-, -, e1, y, he1, htc, hroot⟩ := V.own
  have hq : ∃ q, (lastP W c (2 * (wp t - 8) + trnL W t i % 2)).wait () (trnL W t i / 2 + 1) q ∧ W.H.BasePath q e1 := by
    rcases h with h | ⟨h, rfl⟩
    · obtain ⟨q, h1, -, h3⟩ := late_back TN he1 htc (m := trnL W t i / 2) (s := trnL W t i % 2) (Nat.mod_lt _ (by decide)) (by omega) V.warp
      rw [V.cta, ← m.2] at h1
      exact ⟨q, h1, h3⟩
    · obtain ⟨q, h1, h3⟩ := V.waited TN
      rw [← m.2, ← h] at h1
      have hv := V.writes.2.2 rfl
      rcases hroot with rfl | hroot
      · exact ⟨q, h1, h3⟩
      · exfalso
        have := V.how; simp only [Bool.false_eq_true, ite_false] at this
        obtain ⟨-, _, _, h5⟩ := this
        simp [Exec.issueOf, h5] at hroot
  obtain ⟨q, h1, h2⟩ := hq
  obtain ⟨s, js, bs, h3, h4, h5⟩ := U.heard TN h1
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu
  obtain ⟨-, e0, b, he0, M, -⟩ := hu
  cases wr'
  · simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨-, fp, v, h6⟩ := hv
    rcases hroot with rfl | hroot
    swap
    · simp [Exec.issueOf, h6] at hroot
    refine .inl (ProxyPreserved.cross hne h4.reach (.inr (.inr (.inr ⟨⟨e0, by simp [Exec.issueOf, M.ev], by simp [Exec.asyncOp, he0, AsyncOp.bulk]⟩, h4, .inr fun _ _ _ _ h => by rw [h3] at h; cases h⟩))) (.inl (proxy_own h6 (by simp))) (h5.trans h2))
  · simp only [ite_true] at hv
    obtain ⟨-, e0', b', he0', M', -⟩ := hv
    have : e1 = e0' := own_one' he1 he0' hroot M'
    subst this
    exact M.cause M' hne (h4.reach.path (h5.trans h2))
where
  own_one' {e1 e0' e' : W.E} {t' : Thread k} {i' : Nat} {y y' : Ev Loc} {b' : Access Loc W.E .unit} {c : Nat} (h1 : W.H.ev e1 = .own t' (t', i') 0 y) (h2 : W.H.ev e0' = .own t' (t', i') 0 y') (h3 : e' = e1 ∨ W.H.issueOf e' = some e1) (M : InSmem W c e' e0' b') : e1 = e0' := by
    rcases h3 with rfl | h3
    · rw [M.ev] at h1; cases h1
    · simpa [Exec.issueOf, M.ev, eq_comm] using h3

/-- **A turn's loads are before the slot's later copies**: the lane's proxy fence, the warp's meeting at the turn's end, and the copy's issue. -/
theorem loaded (U : LateUse W c o false e t i) (V : LateUse W c o true e' t' i') (hne : e ≠ e') (h : trnL W t i < trnL W t' i') : W.H.Cause e e' := by
  obtain ⟨m, -⟩ := U.same V
  have T := W.way t
  have hu := U.how; have hv := V.how
  simp only [Bool.false_eq_true, ite_false] at hu
  simp only [ite_true] at hv
  obtain ⟨⟨δ, -, hx⟩, fp, v, he⟩ := hu
  obtain ⟨-, e0, b, he0, M, -⟩ := hv
  have hr := ldLd_lines.1 _ hx
  simp only at hr
  have one : ∀ {u : Thread k} (j : Nat), cntL [5801] (W.st u) j = trnL W u j := fun {u} j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cntL, trnL, cnt, List.mem_singleton]; rw [ih]
  obtain ⟨i5, a, ja, ya, a1, a2, a3, a4, a5, a6, -⟩ := warp_heard m ldLd_lines.2.2.2.2.1 he0 M.plain (n := trnL W t i) (by rw [one]; exact h)
  have a2 := List.mem_singleton.1 a2
  rw [one] at a3
  have hlt : i < i5 := by
    rcases Nat.lt_trichotomy i i5 with h1 | h1 | h1
    · exact h1
    · subst h1; omega
    · have := T.cnt_mono (K := 5801) (show i5 + 1 ≤ i from h1)
      simp only [cnt, show (W.st t i5).pc = 5801 from a2, ite_true] at this
      change trnL W t i5 + 1 ≤ trnL W t i at this; omega
  obtain ⟨g1, g2, -⟩ := T.at_ (q := 5800) a1.le a2 (by decide) (by rw [tail_dom.2.1]; decide) (by decide)
  have g2 : W.pc t (i5 - 1) = 5800 := g2
  have hlt' : i < i5 - 1 := by
    rcases Nat.lt_or_eq_of_le (show i ≤ i5 - 1 by omega) with h1 | h1
    · exact h1
    · rw [← h1] at g2; omega
  obtain ⟨f, hf⟩ := fence_there a4 (show i5 - 1 < i5 by omega) ((congrArg line g2).trans ldLd_lines.2.1)
  have cf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
  have hfc : W.H.ctaOf f = c := (cta_own hf).trans U.cta
  refine .inl (ProxyPreserved.cross hne (path he hf (.inl hlt') (tc_read he) cf).reach (.inl (proxy_own he (by simp))) (.inr (ProxyFence.shared hf M.proxy (M.cta.trans hfc.symm) fun l hl => ?_))
    ((path hf a4 (.inl (by omega)) cf a5).trans (a6.trans (IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], by simp [Exec.issueOf, M.ev]⟩))))
  obtain ⟨o', rfl⟩ := M.fp l (by unfold Exec.In Exec.fp at hl; rw [M.ev] at hl; exact hl)
  exact ⟨(home_sm W c o').2.1, by rw [hfc]; exact (home_sm W c o').1⟩

/-- One copy in a turn. -/
theorem one (TN : Totals W N) (U : LateUse W c o true e t i) (V : LateUse W c o true e' t' i') (h : trnL W t i = trnL W t' i') : e = e' := by
  obtain ⟨m, -⟩ := U.same V
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu hv
  obtain ⟨hpc, e0, b, he0, M, r, hb, -⟩ := hu
  obtain ⟨hpc', e0', b', he0', M', r', hb', -⟩ := hv
  obtain ⟨rfl, rfl⟩ := late_lone m (.inl rfl) U.lt V.lt U.past V.past hpc hpc' h
  obtain ⟨-, -, b0, ls, ld, rr, w, u0, u1, g1, g2, -, -, -, g6, -⟩ := last_events TN hpc he0
  obtain rfl := b0 he0'
  have key : ∀ {x : W.E} {bx : Access Loc W.E .unit} {rx : W.E}, W.H.ev x = .unit e0' bx → bx.op = .copy rx → x = w := fun {x bx rx} h1 h2 => by
    rcases g6 h1 with rfl | rfl | h
    · rw [g1] at h1; cases h1; cases h2
    · rfl
    · rw [h] at h2; cases h2
  exact (key M.ev hb).trans (key M'.ev hb').symm

/-- **Two uses, one of which writes, are in order.** -/
theorem order (TN : Totals W N) (U : LateUse W c o wr e t i) (V : LateUse W c o wr' e' t' i') (hne : e ≠ e') (hw : wr = true) : W.H.Cause e e' ∨ W.H.Cause e' e := by
  subst hw
  rcases Nat.lt_trichotomy (trnL W t i) (trnL W t' i') with h | h | h
  · exact .inl (U.copied TN V hne (.inl h))
  · cases wr'
    · exact .inl (U.copied TN V hne (.inr ⟨h, rfl⟩))
    · exact (hne (U.one TN V h)).elim
  · cases wr'
    · exact .inr (V.loaded U hne.symm h)
    · exact .inr (V.copied TN U hne.symm (.inl h))

/-- **A load has its turn's copy before it.** -/
theorem covered (TN : Totals W N) (R : SafeBuf W 300532992 371311872) (V : LateUse W c o false e t i) (ho : o < 65536) : ∃ x t' i', LateUse W c o true x t' i' ∧ W.H.In x (sm c o) ∧ x ≠ e ∧ W.H.Cause x e ∧ trnL W t' i' = trnL W t i := by
  obtain ⟨-, -, e1, y, he1, -, -⟩ := V.own
  have hw := V.warp; have hw' := W.wp_lt t
  have hs2 : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide)
  have hpc := V.own.1
  obtain ⟨z, L⟩ := last_rules TN (i := 2 * (wp t - 8) + trnL W t i % 2) (by omega) he1 (by omega) V.cta
  obtain ⟨q, hq, -⟩ := V.waited TN
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, -⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (show 1 < 1 + [4096].length by decide)
  rcases lastSeat hs with ⟨-, h, -⟩ | ⟨hpc', -, rfl, -⟩
  · cases h
  obtain ⟨j, y', hroot⟩ := hA.hit.root
  obtain ⟨rfl, rfl, -, ls, ld, r, w, u0, u1, k1, k2, k3, k4, k5, -⟩ := last_events TN hpc' hroot
  have hwt : wp t' = wp t := by omega
  have ht : trnL W t' i' = trnL W t i := by omega
  have hin : W.H.In w (sm c o) := by
    unfold Exec.In Exec.fp; rw [k2]
    have := k5 o (by rw [hwt, ht]; exact V.low) (by rw [hwt, ht]; exact V.high)
    rwa [show t'.1.val = c from h1] at this
  have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, k2, Op.writes]
  obtain ⟨wr, U⟩ := late_use TN R (t := t') (i := i') ⟨i0, _, _, hroot, .inr (by simp [Exec.issueOf, k2])⟩ (by
    have := (W.way t').dom c5430 h3.le (by change within _ (W.pc t' i') = true; rw [hpc']; decide) ((W.way t').pc_lt h3)
    omega) (by rintro ⟨_, _, h⟩; rw [k2] at h; cases h) (.inr hww) hin ho
  obtain rfl := U.writes.1.1 hww
  have hne : w ≠ e := by rintro rfl; have := V.writes.1.1 hww; cases this
  exact ⟨w, t', i', U, hin, hne, U.copied TN V hne (.inr ⟨ht, rfl⟩), ht⟩
end LateUse
end Lachesis.MegaMoe
