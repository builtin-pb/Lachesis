import Kernels.MegaMoeEightGpus.OwnLow

/-! # The uses of the last copies' slots are in order

A round's copy is over for whoever has waited for it; a lane's loads are behind a proxy fence when the warp meets at the round's end; and the next copy into the slot comes a round later, for two rounds later. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem tail_fences : line 6360 = (none, .fence (.proxy (.sp .shared))) ∧ line 5804 = (none, .fence (.proxy (.sp .shared))) := ⟨rfl, rfl⟩
theorem tail_meet : headOf 6361 ≤ 6060 ∧ syncLs [6361] = true ∧ together 6361 = true ∧ Warp.succs 5803 (line 5803).1 (line 5803).2 = [5804] := by decide +kernel

namespace LateUse
variable {c o n n' : Nat} {wr wr' : Bool} {e e' : W.E} {t t' : Thread k} {i i' : Nat}

theorem writes (U : LateUse W c o wr e t i n) : (W.H.Writes e ↔ wr = true) ∧ (W.H.Reads e ↔ wr = false) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, -, fp, v, h, -⟩ := h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, h, Op.writes, Op.reads, Op.mapR]
  · simp only [ite_true] at h
    obtain ⟨-, -, e0, b, -, M, r, h, -⟩ := h
    have hev := M.ev
    rcases b with ⟨fp, op⟩
    subst h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads]

/-- All name the place by one address. -/
theorem address (U : LateUse W c o wr e t i n) : W.H.address e = some 0 := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, -, fp, v, h, -, ha⟩ := h
    unfold Exec.address; rw [h]; exact ha
  · simp only [ite_true] at h
    obtain ⟨-, -, e0, b, -, M, -⟩ := h
    exact M.address

/-- The line, and the event of the thread itself; the lane has ended the rounds before, but one. -/
theorem own (U : LateUse W c o wr e t i n) : 5892 ≤ W.pc t i ∧ W.pc t i < 6360 ∧ n ≤ trnL W t i + 1 ∧ ∃ (e1 : W.E) (y : Ev Loc), W.H.ev e1 = .own t (t, i) 0 y ∧ W.H.tcgen05 e1 = false ∧ (e = e1 ∨ W.H.issueOf e = some e1) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, ⟨δ, hx⟩, fp, v, h, -⟩ := h
    have := lastLd_in _ hx
    exact ⟨by omega, by omega, by omega, e, _, h, by simp [Exec.tcgen05, h], .inl rfl⟩
  · simp only [ite_true] at h
    obtain ⟨h0, h1, e0, b, h2, M, -⟩ := h
    exact ⟨by omega, by omega, by unfold bringL at h0; split at h0 <;> omega, e0, _, h2, M.plain, .inr (by simp [Exec.issueOf, M.ev])⟩

/-- Two uses of one place are of one warp and one slot. -/
theorem same (U : LateUse W c o wr e t i n) (V : LateUse W c o wr' e' t' i' n') : Mate t t' ∧ n % 2 = n' % 2 := by
  have h1 := U.low; have h2 := U.high; have h3 := V.low; have h4 := V.high; have h5 := U.warp; have h6 := V.warp
  have h7 := W.wp_lt t; have h8 := W.wp_lt t'
  unfold lastAt at *
  have h9 : n % 2 < 2 := Nat.mod_lt _ (by decide)
  have h10 : n' % 2 < 2 := Nat.mod_lt _ (by decide)
  have : n % 2 = n' % 2 := by omega
  exact ⟨⟨Fin.ext (U.cta.trans V.cta.symm), by omega⟩, this⟩

/-- **A round's copy is over for whoever waits for it.** -/
theorem heard (TN : ToldAll W) (U : LateUse W c o true e t i n) {q : W.E} (hq : (lastP W c (2 * (wp t - 8) + n % 2)).wait () (n / 2 + 1) q) : ∃ s j b, W.H.ev s = .unit j b ∧ W.H.CompletedBy e s ∧ W.H.BasePath s q := by
  have h := U.how
  simp only [ite_true] at h
  obtain ⟨hn, hpc, e0, b, he0, M, r, hb, -⟩ := h
  have hw := U.warp; have hw' := W.wp_lt t
  have hs : n % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨z, L⟩ := last_rules TN (i := 2 * (wp t - 8) + n % 2) (by omega) he0 (by omega) U.cta
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, hsy⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (show 1 < 1 + [7168].length by decide)
  obtain ⟨uq, jq, vq, k1, k2, k3, k4, k5, k6⟩ := hq
  have m : Mate t' t := ⟨Fin.ext (h1.trans U.cta.symm), by omega⟩
  rcases lastSeat hs with ⟨-, h, -⟩ | ⟨hpc', -, rfl, -⟩
  · cases h
  obtain ⟨rfl, rfl⟩ := late_lone m h3 U.lt h4 U.past (.inl ⟨by simpa using hpc', by simpa using hpc⟩) (by omega)
  obtain ⟨-, -, b0, -⟩ := tail_events hpc he0 (valid_ev TN he0)
  rcases id hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
  · obtain rfl := b0 h6; rw [he0] at h6; cases h6
  obtain rfl := b0 h6
  exact ⟨a, _, _, h7, ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], .inl ⟨⟨i0, by simp [Exec.issueOf, M.ev], by simp [Exec.issueOf, h7]⟩, by simp [Exec.obj, Exec.acc?, h7, Access.signal, Op.obj, Upd.obj]⟩⟩, (hA.sync h1 k6 k1 hsy).2⟩

/-- A load comes behind its lane's wait for the round's row. -/
theorem waited (TN : ToldAll W) (V : LateUse W c o false e t i n) : ∃ q, (lastP W c (2 * (wp t - 8) + n % 2)).wait () (n / 2 + 1) q ∧ W.H.BasePath q e := by
  have T := W.way t
  have h := V.how
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, ⟨δ, hx⟩, fp, v, he, -⟩ := h
  obtain ⟨hr, hr', hh⟩ := lastLd_in _ hx
  simp only at hr hr' hh
  obtain ⟨a1, a2, -⟩ := T.at_ (q := 6060) V.lt.le rfl (T.pc_lt V.lt) (by change headOf (W.pc t i) ≤ _; rw [hh]; decide) hr
  change _ ≤ i at a1
  change W.pc t (i - (W.pc t i - 6060)) = 6060 at a2
  obtain ⟨x, hxe⟩ : ∃ x, x = i - (W.pc t i - 6060) := ⟨_, rfl⟩
  have hix : i = x + (W.pc t i - 6060) := by change W.pc t i - 6060 ≤ i at a1; omega
  rw [← hxe] at a2
  have hxl : x < i := by omega
  have b5 : W.Done t x := V.past x hxl
  have b4 := V.past.mono hxl.le
  have b3 := hxl.trans V.lt
  obtain ⟨u0, u1, hrec⟩ := last_wait b3 b4 a2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.X.all t x 1 0 = some _)
  have e2 : trnL W t x = trnL W t i := T.cnt_same hxl.le fun m m1 m2 hm => by
    obtain ⟨y, rfl⟩ : ∃ y, m = x + y := ⟨m - x, by omega⟩
    obtain ⟨-, g3, -⟩ := T.at_ (q := 6060 + y) V.lt.le rfl (T.pc_lt V.lt) (by change headOf (W.pc t i) ≤ _; rw [hh]; omega) (by change _ < W.pc t i; omega)
    change W.pc t (i - (W.pc t i - (6060 + y))) = 6060 + y at g3
    rw [show i - (W.pc t i - (6060 + y)) = x + y by omega] at g3
    have hm : W.pc t (x + y) = 6361 := hm
    omega
  refine ⟨q, ⟨t, x, u1, V.cta, by have := V.warp; have : trnL W t i % 2 < 2 := Nat.mod_lt _ (by decide); omega, b3, a2, by rw [e2]; omega, ?_⟩, path hq he (.inl hxl) (tc_read hq) (tc_read he)⟩
  rw [hq, V.cta, e2]; rfl

/-- **The copy of a round is before its loads, and before all of the slot's later rounds.** -/
theorem copied (TN : ToldAll W) (U : LateUse W c o true e t i n) (V : LateUse W c o wr' e' t' i' n') (hne : e ≠ e') (h : n < n' ∨ n = n' ∧ wr' = false) : W.H.Cause e e' := by
  obtain ⟨m, hs⟩ := U.same V
  obtain ⟨-, -, hn', e1, y, he1, htc, hroot⟩ := V.own
  have hq : ∃ q, (lastP W c (2 * (wp t - 8) + n % 2)).wait () (n / 2 + 1) q ∧ W.H.BasePath q e1 := by
    rcases h with h | ⟨rfl, rfl⟩
    · obtain ⟨q, h1, -, h3⟩ := late_back TN he1 htc (m := n / 2) (s := n % 2) (Nat.mod_lt _ (by decide)) (by omega) V.warp
      rw [V.cta, ← m.2] at h1
      exact ⟨q, h1, h3⟩
    · obtain ⟨q, h1, h3⟩ := V.waited TN
      rw [← m.2] at h1
      rcases hroot with rfl | hroot
      · exact ⟨q, h1, h3⟩
      · exfalso
        have := V.how; simp only [Bool.false_eq_true, ite_false] at this
        obtain ⟨-, -, _, _, h5, -⟩ := this
        simp [Exec.issueOf, h5] at hroot
  obtain ⟨q, h1, h2⟩ := hq
  obtain ⟨s, js, bs, h3, h4, h5⟩ := U.heard TN h1
  have ad := U.address.trans V.address.symm
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu
  obtain ⟨-, -, e0, b, he0, M, -⟩ := hu
  cases wr'
  · simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨-, -, fp, v, h6, -⟩ := hv
    rcases hroot with rfl | hroot
    swap
    · simp [Exec.issueOf, h6] at hroot
    refine .inl (ProxyPreserved.cross hne h4.reach (.inr (.inr (.inr ⟨⟨e0, by simp [Exec.issueOf, M.ev], by simp [Exec.asyncOp, he0, AsyncOp.bulk]⟩, h4, .inr fun _ _ _ _ h => by rw [h3] at h; cases h⟩))) (.inl (proxy_own h6 (by simp))) (h5.trans h2) ad)
  · simp only [ite_true] at hv
    obtain ⟨-, -, e0', b', he0', M', -⟩ := hv
    have : e1 = e0' := by
      rcases hroot with rfl | h3
      · rw [M'.ev] at he1; cases he1
      · simpa [Exec.issueOf, M'.ev, eq_comm] using h3
    subst this
    exact M.cause M' hne (h4.reach.path (h5.trans h2))

/-- **A round's loads are before the slot's later copies**: the lane's proxy fence, the warp's meeting at the round's end, and the copy's issue. -/
theorem loaded (U : LateUse W c o false e t i n) (V : LateUse W c o true e' t' i' n') (hne : e ≠ e') (h : n < n') : W.H.Cause e e' := by
  obtain ⟨m, hs⟩ := U.same V
  obtain ⟨-, -, hn', -⟩ := V.own
  have ad := U.address.trans V.address.symm
  have T := W.way t
  have hu := U.how; have hv := V.how
  simp only [Bool.false_eq_true, ite_false] at hu
  simp only [ite_true] at hv
  obtain ⟨rfl, ⟨δ, hx⟩, fp, v, he, -⟩ := hu
  obtain ⟨-, -, e0, b, he0, M, -⟩ := hv
  obtain ⟨hr, hr', -⟩ := lastLd_in _ hx
  simp only at hr hr'
  have one : ∀ {u : Thread k} (j : Nat), cntL [6361] (W.st u) j = trnL W u j := fun {u} j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cntL, trnL, cnt, List.mem_singleton]; rw [ih]
  obtain ⟨i5, a, ja, ya, a1, a2, a3, a4, a5, a6, -⟩ := warp_heard m tail_meet.2.1 he0 M.plain (n := trnL W t i) (by rw [one]; omega)
  have a2 := List.mem_singleton.1 a2
  rw [one] at a3
  have hlt : i < i5 := by
    rcases Nat.lt_trichotomy i i5 with h1 | h1 | h1
    · exact h1
    · subst h1; omega
    · have := T.cnt_mono (K := 6361) (show i5 + 1 ≤ i from h1)
      simp only [cnt, show (W.st t i5).pc = 6361 from a2, ite_true] at this
      change trnL W t i5 + 1 ≤ trnL W t i at this; omega
  obtain ⟨g1, g2, -⟩ := T.at_ (q := 6360) a1.le a2 (by decide) (tail_meet.1.trans (by decide)) (by decide)
  have g2 : W.pc t (i5 - 1) = 6360 := g2
  have hlt' : i < i5 - 1 := by
    rcases Nat.lt_or_eq_of_le (show i ≤ i5 - 1 by omega) with h1 | h1
    · exact h1
    · rw [← h1] at g2; omega
  obtain ⟨f, hf⟩ := fence_there a4 (show i5 - 1 < i5 by omega) ((congrArg line g2).trans tail_fences.1)
  have cf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
  have hfc : W.H.ctaOf f = (k.κ.val, c) := (cta_own hf).trans (by rw [U.cta])
  refine .inl (ProxyPreserved.cross hne (path he hf (.inl hlt') (tc_read he) cf).reach (.inl (proxy_own he (by simp))) (.inr (ProxyFence.shared hf M.proxy (M.cta.trans hfc.symm) fun l hl => ?_))
    ((path hf a4 (.inl (by omega)) cf a5).trans (a6.trans (IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, M.ev, M.obj], by simp [Exec.issueOf, M.ev]⟩))) ad)
  obtain ⟨o', rfl⟩ := M.mem hl
  exact ⟨(home_sm W c o').2, by rw [hfc]; exact (home_sm W c o').1⟩

/-- One copy in a round. -/
theorem one (TN : ToldAll W) (U : LateUse W c o true e t i n) (V : LateUse W c o true e' t' i' n') (h : n = n') : e = e' := by
  obtain ⟨m, -⟩ := U.same V
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu hv
  obtain ⟨n1, hpc, e0, b, he0, M, r, hb, -⟩ := hu
  obtain ⟨n2, hpc', e0', b', he0', M', r', hb', -⟩ := hv
  obtain ⟨rfl, rfl⟩ := late_lone m U.lt V.lt U.past V.past (.inl ⟨by simpa using hpc, by simpa using hpc'⟩) (by omega)
  obtain ⟨-, -, b0, rr, w, u0, u1, g1, g2, g6, -⟩ := tail_events hpc he0 (valid_ev TN he0)
  obtain rfl := b0 he0'
  have key : ∀ {x : W.E} {bx : Access Loc W.E .unit} {rx : W.E}, W.H.ev x = .unit e0' bx → bx.op = .copy rx → x = w := fun {x bx rx} h1 h2 => by
    rcases g6 h1 with rfl | rfl | h
    · rw [g1] at h1; cases h1; cases h2
    · rfl
    · rw [h] at h2; cases h2
  exact (key M.ev hb).trans (key M'.ev hb').symm

/-- **Two uses, one of which writes, are in order.** -/
theorem order (TN : ToldAll W) (U : LateUse W c o wr e t i n) (V : LateUse W c o wr' e' t' i' n') (hne : e ≠ e') (hw : wr = true) : W.H.Cause e e' ∨ W.H.Cause e' e := by
  subst hw
  rcases Nat.lt_trichotomy n n' with h | h | h
  · exact .inl (U.copied TN V hne (.inl h))
  · cases wr'
    · exact .inl (U.copied TN V hne (.inr ⟨h, rfl⟩))
    · exact (hne (U.one TN V h)).elim
  · cases wr'
    · exact .inr (V.loaded U hne.symm h)
    · exact .inr (V.copied TN U hne.symm (.inl h))

/-- **A load has its round's copy before it.** -/
theorem covered (TN : ToldAll W) (F : Fetched W) (V : LateUse W c o false e t i n) (ho : o < 114688) : ∃ x t' i', LateUse W c o true x t' i' n ∧ W.H.In x (sm k c o) ∧ x ≠ e ∧ W.H.Cause x e := by
  obtain ⟨hpc, hpc2, -, e1, y, he1, -, -⟩ := V.own
  have hw := V.warp; have hw' := W.wp_lt t
  have hs2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨z, L⟩ := last_rules TN (i := 2 * (wp t - 8) + n % 2) (by omega) he1 (by omega) V.cta
  obtain ⟨q, hq, -⟩ := V.waited TN
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, -⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (show 1 < 1 + [7168].length by decide)
  rcases lastSeat hs with ⟨-, h, -⟩ | ⟨hpc', -, rfl, -⟩
  · cases h
  obtain ⟨j, y', hroot⟩ := hA.hit.root
  obtain ⟨rfl, rfl, -, r, w, u0, u1, k1, k2, -⟩ := tail_events hpc' hroot (valid_ev TN hroot)
  have hwt : wp t' = wp t := by omega
  have ht : bringL W t' i' = n := by omega
  have hin : W.H.In w (sm k c o) := (in_unit k2).2 (Epi.mem_piece.2 ⟨h1.symm, by rw [hwt, ht]; exact V.low, by rw [hwt, ht]; exact V.high⟩)
  have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, k2, Op.writes]
  obtain ⟨wr, n', U⟩ := late_use TN F (t := t') (i := i') ⟨i0, _, _, hroot, .inr (by simp [Exec.issueOf, k2])⟩ (by
    have := (W.way t').dom c5803 h3.le (by change within _ (W.pc t' i') = true; rcases hpc' with h | h <;> rw [h] <;> decide) (by change W.pc t' i' < tlen; unfold tlen; omega)
    omega) (.inr hww) hin ho
  obtain rfl := U.writes.1.1 hww
  obtain rfl : n' = n := by have := U.how; simp only [ite_true] at this; exact this.1.trans ht
  have hne : w ≠ e := by rintro rfl; have := V.writes.1.1 hww; cases this
  exact ⟨w, t', i', U, hin, hne, U.copied TN V hne (.inr ⟨rfl, rfl⟩)⟩
end LateUse
end Lachesis.MegaMoeEightGpus
