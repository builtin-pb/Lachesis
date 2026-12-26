import Kernels.MegaMoe.OwnRows

/-! # A turn's uses of a warp's place are over for whoever is past the turn -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem c0 : ∀ q < len, potOk (tab [(0, 578, 0), (616, 852, 0), (5924, 5929, 0)]) [(5430, 1)] q = true := tab_ok (by decide +kernel)
theorem g556 : ∀ q < len, potOk (tab [(0, 425, 0), (425, 557, 1), (557, 578, 0), (616, 852, 0), (5924, 5929, 0)]) [(424, 1), (556, -1)] q = true := tab_ok (by decide +kernel)
theorem b577 : ∀ q < len, potOk (tab [(0, 365, 0), (365, 578, 1), (616, 852, 1), (5924, 5929, 1)]) [(364, 1), (577, 1), (2758, 1), (5430, 1)] q = true := tab_ok (by decide +kernel)
theorem body_tab : (∀ q < 900, 425 ≤ q ∧ q < 575 ∨ 687 ≤ q ∧ q < 847 → tab [(0, 578, 0), (616, 852, 0), (5924, 5929, 0)] q = some 0 ∧ tab [(0, 365, 0), (365, 578, 1), (616, 852, 1), (5924, 5929, 1)] q = some 1) := by decide +kernel
theorem q577 : ∀ q < len, potOk (tab [(0, 578, 0), (616, 687, 0), (687, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(686, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem late1 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5431, 1)]) [(364, 1), (577, 1), (2758, 1), (5430, 1)] q = true := tab_ok (by decide +kernel)
theorem bar1_role : ∀ p ∈ [2758, 5430], ∀ w < 4, ∀ r < 2, (roleAt p).testBit (2 * w + r) = false := by decide +kernel
theorem x554 : ∀ q < len, potOk (tab [(0, 546, 0), (546, 555, 1), (555, 578, 0), (616, 852, 0), (5924, 5929, 0)]) [(545, 1), (554, -1)] q = true := tab_ok (by decide +kernel)
theorem chosen551 : soleOk 545 551 = true ∧ straightOk 545 551 = true ∧ together 545 = true ∧ syncLs [554] = true ∧ flat 551 554 = true ∧ headOf 557 ≤ 554 ∧ together 846 = true := by decide +kernel
/-- Each copy out comes behind a wait of its own lane. -/
def outWait : List (Nat × Nat) := [(537, 533), (804, 800), (823, 819)]
theorem outWait_ok : (outWait.all fun (p, q) => Nat.ble (headOf p) q && Nat.blt p len && Nat.beq q (p - 4) && !(Nat.ble q 846 && Nat.blt 846 p) && pullWait.any (Nat.beq q)) = true := by decide +kernel

theorem cnt1 (st : Nat → State) : ∀ i, (cntL (barLs 1) st i : Int) = weigh st [(364, 1), (577, 1), (2758, 1), (5430, 1)] i
  | 0 => rfl
  | i + 1 => by
    rw [weigh_succ, ← cnt1 st i]
    simp only [cntL, barLs]
    push_cast
    congr 1
    by_cases h1 : (st i).pc = 364
    · rw [h1]; rfl
    by_cases h2 : (st i).pc = 577
    · rw [h2]; rfl
    by_cases h3 : (st i).pc = 2758
    · rw [h3]; rfl
    by_cases h4 : (st i).pc = 5430
    · rw [h4]; rfl
    · have e : ∀ K, (st i).pc ≠ K → Nat.beq K (st i).pc = false := fun K h => by rw [beq_dec]; exact decide_eq_false (Ne.symm h)
      simp only [List.mem_cons, h1, h2, h3, h4, List.not_mem_nil, or_false, ite_false, wt, e _ h1, e _ h2, e _ h3, e _ h4, cond_false]

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

theorem row_body {p δ : Nat} (h : (p, δ) ∈ pullIn ∨ (p, δ) ∈ pullOut) : (425 ≤ p ∧ p < 555 ∨ 687 ≤ p ∧ p < 827) := by
  simp only [pullIn, pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
theorem _root_.Lachesis.MegaMoe.RowUse.at_ {c o i δ : Nat} {wr : Bool} {e e0 : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i δ b) : ((W.pc t i, δ) ∈ pullIn ∨ (W.pc t i, δ) ∈ pullOut) ∧ ∃ y, W.H.ev e0 = .own t (t, i) 0 (.issue y) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h; exact ⟨.inr h.1, _, h.2.1⟩
  · simp only [ite_true] at h; exact ⟨.inl h.1, _, h.2.1⟩

/-- **The turn's waits have heard a copy in.** -/
theorem in_heard {N : Nat → Nat} (TN : Totals W N) {c o i δ : Nat} {w e0 q : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o true w e0 t i δ b) (hq : (pullP W c (wp t)).wait () (trn W t i + 1) q) : ∃ s, W.H.CompletedBy w s ∧ W.H.BasePath s q := by
  classical
  have hhow := U.how
  simp only [ite_true] at hhow
  obtain ⟨hx, he0, -⟩ := hhow
  have hb := row_body (.inl hx)
  obtain ⟨z, L⟩ := pull_rules TN U.four he0 (by omega) U.cta
  have hal : W.pc t i = 716 → ¬Alone W c (wp t) (trn W t i) := fun h ⟨u, j, g1, g2, g3, g4, g5, g6, g7⟩ =>
    one_kind (t := u) (u := t) ⟨Fin.ext (g1.trans U.cta.symm), g2⟩ g3 U.lt g4 U.past ⟨g5, g6⟩ (by omega) g7
  obtain ⟨p, hp, hsl⟩ : ∃ p, (W.pc t i, p, 0, (-2048 : Int)) ∈ pullSeat ∧ p < ((pullP W c (wp t)).mode () (trn W t i)).slots := by
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨1, by rw [h]; decide, ?_⟩
      change 1 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
      split <;> decide
    · refine ⟨1, by rw [h]; decide, ?_⟩
      change 1 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
      split <;> decide
    · refine ⟨2, by rw [h]; decide, ?_⟩
      change 2 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
      rw [ite_eq_right (hal h)]; decide
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, hsy⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) p hsl
  obtain ⟨uq, jq, vq, k1, k2, k3, k4, k5, k6⟩ := hq
  have m : Mate t' t := ⟨Fin.ext (h1.trans U.cta.symm), h2⟩
  have hpc : W.pc t' i' = W.pc t i ∧ a1 = 0 := by
    simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs hp
    have : ¬(W.pc t i = 438 ∧ W.pc t' i' = 700) := fun h => one_kind m.symm U.lt h3 U.past h4 (by omega) (by omega) h5.symm
    have : ¬(W.pc t i = 700 ∧ W.pc t' i' = 438) := fun h => one_kind m h3 U.lt h4 U.past (by omega) (by omega) h5
    omega
  obtain ⟨hpc, rfl⟩ := hpc
  obtain ⟨K, hK⟩ := seat_K hp
  obtain ⟨rfl, rfl⟩ := lone_one m hK h3 U.lt h4 U.past hpc rfl h5
  obtain ⟨-, -, b0, -⟩ := in_events TN hx he0
  rcases id hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
  · obtain rfl := b0 h6; rw [he0] at h6; cases h6
  obtain rfl := b0 h6
  refine ⟨a, ⟨by simp [Exec.obj, Exec.acc?, U.mem.ev, U.mem.obj], .inl ⟨⟨i0, by simp [Exec.issueOf, U.mem.ev], by simp [Exec.issueOf, h7]⟩, by simp [Exec.obj, Exec.acc?, h7, Access.signal, Op.obj, Upd.obj]⟩⟩, ?_⟩
  exact (hA.sync h1 k6 k1 hsy).2

/-- **A copy out comes behind its turn's wait.** -/
theorem out_waited {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i δ j : Nat} {e0 : W.E} {y : Ev Loc} (hx : (W.pc t i, δ) ∈ pullOut) (he : W.H.ev e0 = .own t (t, i) j y) (hc : W.H.tcgen05 e0 = false) : ∃ q, (pullP W t.1 (wp t)).wait () (trn W t i + 1) q ∧ W.H.BasePath q e0 := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨⟨p, p'⟩, hg, hpe⟩ : ∃ x ∈ outWait, W.pc t i = x.1 := by
    simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨_, .head _, rfl⟩
    · exact ⟨_, .tail _ (.head _), rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
  have hpe : W.pc t i = p := hpe
  have hG := List.all_eq_true.1 outWait_ok _ hg
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hG
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hG
  have hpw : p' ∈ pullWait := by obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 g5; rw [Nat.beq_eq] at h2; exact h2 ▸ h1
  have hb := row_body (.inr hx)
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := p') hi.le hpe g2 g1 (by omega)
  have m2 : W.pc t (i - (p - p')) = p' := m2
  have hw : W.pc t (i - (p - p')) ∈ pullWait := by rw [m2]; exact hpw
  have e1 : trn W t (i - (p - p')) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m n1 n2 hq => by
    obtain ⟨-, n3, -⟩ := T.at_ (q := p' + (m - (i - (p - p')))) hi.le hpe g2 (by omega) (by omega)
    rw [show i - (p - (p' + (m - (i - (p - p'))))) = m by omega, hq] at n3; omega
  have hd : W.Done t (i - (p - p')) := hp _ (by omega)
  obtain ⟨u0, u1, hrec⟩ := pull_wait m3 (hp.mono (by omega)) hw (done_valid TN m3 hd)
  obtain ⟨q, hq⟩ := hd ((own_of (List.getElem?_eq_getElem m3)).2 (by rw [hrec]; rfl) : ownAt W.runs t _ 1 0 = some _)
  refine ⟨q, ⟨t, _, u1, rfl, rfl, m3, hw, by rw [e1], by rw [hq, e1]⟩, path hq he (.inl (by omega)) (tc_read hq) hc⟩

/-- **A lane past its warp's last turn has heard the turn's waits.** -/
theorem single_back {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i i2 j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (h2 : i2 ≤ i) (hpc : W.pc t i2 = 557) : ∃ q, (pullP W t.1 (wp t)).wait () (trn W t i2 + 1) q ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨a1, a2, a3, a5, a6, a7, a8⟩ := chosen551
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 554) (i := i2) (by omega) hpc (by decide) a7 (by decide)
  have h0 : 0 < cnt (W.st t) 545 (i2 - (557 - 554)) := by
    have := T.pot x554 (i := i2 - (557 - 554)) (by omega) (a := 1) (T.pc_lt (by omega)) (by rw [m2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  have e1 : trn W t (i2 - (557 - 554)) = trn W t i2 := T.cnt_same (Nat.sub_le ..) fun m n1 n2 hq => by
    obtain ⟨-, n3, -⟩ := T.at_ (q := 554 + (m - (i2 - (557 - 554)))) (i := i2) (by omega) hpc (by decide) (by omega) (by omega)
    rw [show i2 - (557 - (554 + (m - (i2 - (557 - 554))))) = m by omega, hq] at n3; omega
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6, b7⟩ := chosen a1 a2 (by decide) (by decide) a3 a5 a6 x554 (β := 1) (by decide) he hc (i' := i2 - (557 - 554)) (by omega) m2 h0
  have hw : W.pc u J ∈ pullWait := by rw [b2]; decide
  obtain ⟨u0, u1, hrec⟩ := pull_wait b3 b4 hw (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.runs u J 1 0 = some _)
  have e2 : trn W u J = trn W t i2 := (b6 846 a8 (.inr (by decide))).trans e1
  obtain ⟨c1, -⟩ := b7 hq (tc_read hq)
  exact ⟨q, ⟨u, J, u1, congrArg Fin.val b1.1, b1.2, b3, hw, by rw [e2], by rw [hq, e2, b1.1, b1.2]⟩, c1⟩

/-- **A use of the place is over for a lane of its warp that is past the turn's end.** -/
theorem turn_gone {N : Nat → Nat} (TN : Totals W N) {c o i δ ia i2 j : Nat} {wr : Bool} {e e0 a : W.E} {t u : Thread k} {b : Access Loc W.E .unit} {y : Ev Loc} (U : RowUse W c o wr e e0 t i δ b) (hm : Mate t u) (ha : W.H.ev a = .own u (u, ia) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 < ia) (hr : W.pc u i2 = 846 ∨ W.pc u i2 = 557) (hn : trn W u i2 = trn W t i) : W.H.BaseCause e a := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨f, J, -, -, -, -, h3, h4⟩ := out_over hm ha ca h2.le (by rcases hr with h | h <;> rw [h] <;> decide) h.1 hn.symm h.2.1
    exact (h3 U.mem.ev U.mem.obj).reach.path h4
  · have hq : ∃ q, (pullP W c (wp t)).wait () (trn W t i + 1) q ∧ W.H.BasePath q a := by
      rw [← U.cta, hm.1, hm.2, ← hn]
      rcases hr with hr | hr
      · obtain ⟨q, h1, -, h3⟩ := turn_back TN ha ca (n := trn W u i2) (by
          have := (W.way u).cnt_mono (K := 846) (show i2 + 1 ≤ ia from h2)
          simp only [cnt, show (W.st u i2).pc = 846 from hr, ite_true] at this; exact this)
        exact ⟨q, h1, h3⟩
      · exact single_back TN ha ca h2.le hr
    obtain ⟨q, h1, h3⟩ := hq
    obtain ⟨s, h4, h5⟩ := in_heard TN U h1
    exact h4.reach.path (h5.trans h3)

/-- **The block's last barrier but one is behind every turn.** -/
theorem rows_gone {N : Nat → Nat} (TN : Totals W N) {c o i δ ie j : Nat} {wr : Bool} {e e0 a : W.E} {t t' : Thread k} {b : Access Loc W.E .unit} {y : Ev Loc} (U : RowUse W c o wr e e0 t i δ b) (hc : t'.1.val = c) (hw : 8 ≤ wp t') (ha : W.H.ev a = .own t' (t', ie) j y) (ca : W.H.tcgen05 a = false) (h5430 : cnt (W.st t') 5430 ie = 1) : W.H.BaseCause e a := by
  have T := W.way t
  obtain ⟨hx, y0, he0⟩ := U.at_
  have hb := row_body hx
  have ht : wp t ∈ barW (1 : Fin 16).val := by
    have := U.four; have : ∀ w < 4, w ∈ barW (1 : Fin 16).val := by decide
    exact this _ U.four
  have ht' : wp t' ∈ barW (1 : Fin 16).val := by
    have h1 := W.wp_lt t'
    have : ∀ w < 16, 8 ≤ w → w ∈ barW (1 : Fin 16).val := by decide
    exact this _ h1 hw
  have T' := W.way t'
  have hie := ev_lt ha
  -- the other thread has come to the barrier twice
  obtain ⟨jb, j1, j2, j3⟩ := visit_no (st := W.st t') (K := 5430) (n := 0) (i := ie) (by omega)
  have two : 1 < cntL (barLs 1) (W.st t') ie := by
    have h1 := T'.pot late1 (i := jb) (by omega) (a := 1) (T'.pc_lt (by omega)) (by rw [j2]; decide)
    rw [← cnt1] at h1
    have h2 := cntL_mono (L := barLs 1) (st := W.st t') (show jb + 1 ≤ ie from j1)
    simp only [cntL, show (W.st t' jb).pc ∈ barLs 1 from by rw [j2]; decide, ite_true] at h2
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 1) (W.st t') ie ≠ 0 by omega)
  obtain ⟨ib, b1, u0, v0, a0, q, b2, b3, b4⟩ := bar_back (b := 1) ha ht' hn
  obtain ⟨ih, v, aa, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard b4 (show 1 < n + 1 by omega) (U.cta.trans hc.symm) ht
  have c1 : W.H.tcgen05 aa = false := by unfold Exec.tcgen05; rw [f5]
  have h8 : W.H.BasePath aa a := (Relation.TransGen.single (f7.edge (not_restrictedFence_acc f5) (not_restrictedFence_acc b3))).trans (path b3 ha (.inl b1) (tc_read b3) ca)
  have h577 : W.pc t ih = 577 := by
    have f3 : W.pc t ih ∈ [364, 577, 2758, 5430] := f3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at f3
    have no : W.pc t ih ∈ [2758, 5430] → False := fun h => by
      have h1 := bar1_role _ h (wp t) U.four (rk t) (rk_lt t)
      rw [role f1 f2 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)] at h1; cases h1
    rcases f3 with h | h | h | h
    · have h1 := T.pot b577 (i := ih) f1.le (a := 0) (T.pc_lt f1) (by rw [show (W.st t ih).pc = 364 from h]; decide)
      rw [← cnt1] at h1; have : cntL (barLs 1) (W.st t) ih = 1 := f4; omega
    · exact h
    · exact (no (by rw [h]; decide)).elim
    · exact (no (by rw [h]; decide)).elim
  have hlt : i < ih := by
    by_contra h
    have h1 := T.pot b577 (i := i) U.lt.le (a := 1) (T.pc_lt U.lt) (body_tab _ (by change W.pc t i < 900; omega) (by change 425 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 847; omega)).2
    rw [← cnt1] at h1
    have h2 : ih ≠ i := fun h => by rw [h] at h577; omega
    have h3 := cntL_mono (L := barLs 1) (st := W.st t) (show ih + 1 ≤ i by omega)
    simp only [cntL, show (W.st t ih).pc ∈ barLs 1 from f3, ite_true] at h3
    have : cntL (barLs 1) (W.st t) ih = 1 := f4; omega
  suffices ∃ i2 < ih, (W.pc t i2 = 846 ∨ W.pc t i2 = 557) ∧ trn W t i2 = trn W t i by
    obtain ⟨i2, h1, h2, h3⟩ := this
    exact (turn_gone TN U ⟨rfl, rfl⟩ f5 c1 h1 h2 h3).path h8
  obtain ⟨jb2, k1, k2, k3⟩ := began U.lt (by omega)
  rcases hb with hb | hb
  · rw [ite_eq_left (by omega)] at k2
    have h1 := T.pot g556 (i := ih) f1.le (a := 0) (T.pc_lt f1) (by rw [show (W.st t ih).pc = 577 from h577]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    have h2 := T.cnt_mono (K := 424) (show jb2 + 1 ≤ ih by omega)
    simp only [cnt, show (W.st t jb2).pc = 424 from k2, ite_true] at h2
    obtain ⟨i3, l1, l2, -⟩ := visit_no (st := W.st t) (K := 556) (n := 0) (i := ih) (by omega)
    have l3 : W.pc t (i3 + 1) = 557 := by
      have hm : (line (W.pc t i3)).2.mask.isSome := by rw [show W.pc t i3 = 556 from l2]; decide +kernel
      obtain ⟨hs, m, hl⟩ := syncLs_at grp_ok.2.1 (.head _ : 556 ∈ [556])
      have hr := List.getElem?_eq_getElem (show i3 < (W.runs t).length by omega)
      have hf := W.clean f2 l1 hr hm
      have := (W.nx hr).straight ((congrArg line l2).trans hl) rfl (.inr hf)
      rw [show W.pc t (i3 + 1) = _ from this, l2]
    have l4 : i3 + 1 < ih := by
      have : i3 + 1 ≠ ih := fun h => by rw [h, h577] at l3; cases l3
      omega
    refine ⟨i3 + 1, l4, .inr l3, ?_⟩
    obtain ⟨jc, m1, m2, m3⟩ := began (W := W) (t := t) (i := i3 + 1) (by omega) (by rw [l3]; decide)
    rw [l3, ite_eq_left (by decide)] at m2
    have z : ∀ {x}, x < (W.runs t).length → W.pc t x = 424 → cnt (W.st t) 424 x = 0 := fun {x} h1 h2 => by
      have := T.pot s424 (i := x) h1.le (a := 0) (T.pc_lt h1) (by rw [show (W.st t x).pc = 424 from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    obtain rfl := T.visit_eq m2 k2 ((z (by omega) m2).trans (z (by have := U.lt; omega) k2).symm)
    rw [← m3, k3]
  · rw [ite_eq_right (by omega)] at k2
    have h1 := T.pot q577 (i := ih) f1.le (a := 0) (T.pc_lt f1) (by rw [show (W.st t ih).pc = 577 from h577]; decide)
    have h2 := T.pot q577 (i := jb2) (by have := U.lt; omega) (a := 0) (T.pc_lt (by have := U.lt; omega)) (by rw [show (W.st t jb2).pc = 686 from k2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
    have h3 := T.cnt_mono (K := 686) (show jb2 + 1 ≤ ih by omega)
    simp only [cnt, show (W.st t jb2).pc = 686 from k2, ite_true] at h3
    unfold trn at k3
    obtain ⟨i2, l1, l2, l3⟩ := visit_no (st := W.st t) (K := 846) (n := trn W t i) (i := ih) (by unfold trn; omega)
    exact ⟨i2, l1, .inl l2, l3⟩
end World
end Lachesis.MegaMoe
