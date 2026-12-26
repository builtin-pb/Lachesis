import Kernels.MegaMoeEightGpus.OwnRows

/-! # A turn's uses of a warp's place are over for whoever is past the turn -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem b784 : ∀ q < tlen, potOk (tab [(0, 531, 0), (531, 785, 1), (785, 860, 2), (6487, 6492, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)
theorem gone_late : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3279, 0), (3279, 5804, 1), (6492, 6502, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)
theorem bar1_role : ∀ p ∈ [3278, 5803], ∀ w < 4, ∀ r < 2, (roleAt p).testBit (2 * w + r) = false := by decide +kernel
theorem head757 : headOf 757 ≤ 753 := by decide +kernel

theorem bar1_cnt (st : Nat → State) : ∀ i, (cntL (barLs 1) st i : Int) = weigh st [(530, 1), (784, 1), (3278, 1), (5803, 1)] i
  | 0 => rfl
  | i + 1 => by
    rw [weigh_succ, ← bar1_cnt st i]
    simp only [cntL, barLs]
    push_cast
    congr 1
    by_cases h1 : (st i).pc = 530
    · rw [h1]; rfl
    by_cases h2 : (st i).pc = 784
    · rw [h2]; rfl
    by_cases h3 : (st i).pc = 3278
    · rw [h3]; rfl
    by_cases h4 : (st i).pc = 5803
    · rw [h4]; rfl
    · have e : ∀ K, (st i).pc ≠ K → Nat.beq K (st i).pc = false := fun K h => by rw [beq_dec]; exact decide_eq_false (Ne.symm h)
      simp only [List.mem_cons, h1, h2, h3, h4, List.not_mem_nil, or_false, ite_false, wt, e _ h1, e _ h2, e _ h3, e _ h4, Bool.cond_false]

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem _root_.Lachesis.MegaMoeEightGpus.RowUse.at_ {c o i : Nat} {wr : Bool} {e e0 : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i b) : (W.pc t i = 680 ∨ W.pc t i = 757) ∧ ∃ y, W.H.ev e0 = .own t (t, i) 0 (.issue y) := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h; exact ⟨.inr h.1, _, h.2.1⟩
  · simp only [ite_true] at h; exact ⟨.inl h.1, _, h.2.1⟩

/-- **The turn's wait has heard the copy in.** -/
theorem in_heard (TN : ToldAll W) {c o i : Nat} {w e0 q : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o true w e0 t i b) (hq : (pullP W c (wp t)).wait () (trn W t i + 1) q) : ∃ s, W.H.CompletedBy w s ∧ W.H.BasePath s q := by
  have hhow := U.how
  simp only [ite_true] at hhow
  obtain ⟨hx, he0, -⟩ := hhow
  obtain ⟨z, L⟩ := pull_rules TN U.four he0 (by omega) U.cta
  obtain ⟨a, ⟨t', i', a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩, -, hsy⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (by change 1 < 1 + 1; decide)
  obtain ⟨uq, jq, vq, k1, k2, k3, k4, k5, k6⟩ := hq
  have m : Mate t' t := ⟨Fin.ext (h1.trans U.cta.symm), h2⟩
  rcases pullSeat_is hs with ⟨-, h, -⟩ | ⟨hpc, -, rfl, rfl⟩
  · cases h
  obtain ⟨rfl, rfl⟩ := lone_one m (p := 680) (K := 662) (by decide) h3 U.lt h4 U.past hpc hx h5
  obtain ⟨-, -, b0, -⟩ := in_events TN hx he0
  rcases id hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
  · obtain rfl := b0 h6; rw [he0] at h6; cases h6
  obtain rfl := b0 h6
  refine ⟨a, ⟨by simp [Exec.obj, Exec.acc?, U.mem.ev, U.mem.obj], .inl ⟨⟨i0, by simp [Exec.issueOf, U.mem.ev], by simp [Exec.issueOf, h7]⟩, by simp [Exec.obj, Exec.acc?, h7, Access.signal, Op.obj, Upd.obj]⟩⟩, ?_⟩
  exact (hA.sync h1 k6 k1 hsy).2

/-- **The copy out comes behind its turn's wait.** -/
theorem out_waited (TN : ToldAll W) {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} (hx : W.pc t i = 757) (he : W.H.ev e0 = .own t (t, i) j y) (hc : W.H.tcgen05 e0 = false) : ∃ q, (pullP W t.1 (wp t)).wait () (trn W t i + 1) q ∧ W.H.BasePath q e0 := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := 753) hi.le hx (by decide) head757 (by decide)
  have m2 : W.pc t (i - (757 - 753)) = 753 := m2
  have e1 : trn W t (i - (757 - 753)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m n1 n2 hq => by
    obtain ⟨-, n3, -⟩ := T.at_ (q := 753 + (m - (i - (757 - 753)))) hi.le hx (by decide) (head757.trans (by omega)) (by omega)
    rw [show i - (757 - (753 + (m - (i - (757 - 753))))) = m by omega, hq] at n3; omega
  have hd : W.Done t (i - (757 - 753)) := hp _ (by omega)
  obtain ⟨u0, u1, hrec⟩ := pull_wait m3 (hp.mono (by omega)) m2 (done_valid TN m3 hd)
  obtain ⟨q, hq⟩ := hd ((own_of (List.getElem?_eq_getElem m3)).2 (by rw [hrec]; rfl) : ownAt W.runs t _ 1 0 = some _)
  refine ⟨q, ⟨t, _, u1, rfl, rfl, m3, m2, by rw [e1], by rw [hq, e1]⟩, path hq he (.inl (by omega)) (tc_read hq) hc⟩

/-- **A use of the place is over for a lane of its warp that is past the turn's end.** -/
theorem turn_gone (TN : ToldAll W) {c o i ia i2 j : Nat} {wr : Bool} {e e0 a : W.E} {t u : Thread k} {b : Access Loc W.E .unit} {y : Ev Loc} (U : RowUse W c o wr e e0 t i b) (hm : Mate t u) (ha : W.H.ev a = .own u (u, ia) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 < ia) (hr : W.pc u i2 = 777) (hn : trn W u i2 = trn W t i) : W.H.BaseCause e a := by
  have h := U.how
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨f, J, -, -, h3, h4⟩ := out_over hm ha ca h2.le (by omega) h.1 hn.symm h.2.1
    exact (h3 U.mem.ev U.mem.obj).reach.path h4
  · obtain ⟨q, h1, -, h3⟩ := turn_back TN ha ca (n := trn W u i2) (by
      have := (W.way u).cnt_mono (K := 777) (show i2 + 1 ≤ ia from h2)
      simp only [cnt, show (W.st u i2).pc = 777 from hr, ite_true] at this; exact this)
    rw [← hm.1, ← hm.2, U.cta, hn] at h1
    obtain ⟨s, h4, h5⟩ := in_heard TN U h1
    exact h4.reach.path (h5.trans h3)

/-- **The block's last barrier but one is behind every turn.** -/
theorem rows_gone (TN : ToldAll W) {c o i ie j : Nat} {wr : Bool} {e e0 a : W.E} {t t' : Thread k} {b : Access Loc W.E .unit} {y : Ev Loc} (U : RowUse W c o wr e e0 t i b) (hc : t'.1.val = c) (hw : 8 ≤ wp t') (ha : W.H.ev a = .own t' (t', ie) j y) (ca : W.H.tcgen05 a = false) (h5803 : cnt (W.st t') 5803 ie = 1) : W.H.BaseCause e a := by
  have T := W.way t
  obtain ⟨hx, y0, he0⟩ := U.at_
  have hb : 663 ≤ W.pc t i ∧ W.pc t i < 778 := by omega
  have ht : wp t ∈ barW (1 : Fin 16).val := by
    have : ∀ w < 4, w ∈ barW (1 : Fin 16).val := by decide
    exact this _ U.four
  have ht' : wp t' ∈ barW (1 : Fin 16).val := by
    have h1 := W.wp_lt t'
    have : ∀ w < 16, 8 ≤ w → w ∈ barW (1 : Fin 16).val := by decide
    exact this _ h1 hw
  have T' := W.way t'
  have hie := ev_lt ha
  -- the other thread has come to the barrier twice
  obtain ⟨jb, j1, j2, j3⟩ := visit_no (st := W.st t') (K := 5803) (n := 0) (i := ie) (by omega)
  have two : 1 < cntL (barLs 1) (W.st t') ie := by
    have h1 := T'.pot gone_late (i := jb) (by omega) (a := 1) (by rw [j2]; decide) (by rw [j2]; decide)
    rw [← bar1_cnt] at h1
    have h2 := cntL_mono (L := barLs 1) (st := W.st t') (show jb + 1 ≤ ie from j1)
    simp only [cntL, show (W.st t' jb).pc ∈ barLs 1 from by rw [j2]; decide, ite_true] at h2
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 1) (W.st t') ie ≠ 0 by omega)
  obtain ⟨ib, b1, u0, v0, a0, q, b2, b3, b4⟩ := bar_back (b := 1) ha ht' hn
  obtain ⟨ih, v, aa, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard b4 (show 1 < n + 1 by omega) (U.cta.trans hc.symm) ht
  have c1 : W.H.tcgen05 aa = false := by unfold Exec.tcgen05; rw [f5]
  have h8 : W.H.BasePath aa a := (Relation.TransGen.single (f7.edge (not_restrictedFence_acc f5) (not_restrictedFence_acc b3))).trans (path b3 ha (.inl b1) (tc_read b3) ca)
  have h784 : W.pc t ih = 784 := by
    have f3 : W.pc t ih ∈ [530, 784, 3278, 5803] := f3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at f3
    have no : W.pc t ih ∈ [3278, 5803] → False := fun h => by
      have h1 := bar1_role _ h (wp t) U.four (rk t) (rk_lt t)
      rw [role f1 f2 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)] at h1; cases h1
    rcases f3 with h | h | h | h
    · have h1 := T.pot b784 (i := ih) f1.le (a := 0) (by rw [show (W.st t ih).pc = 530 from h]; decide) (by rw [show (W.st t ih).pc = 530 from h]; decide)
      rw [← bar1_cnt] at h1; have : cntL (barLs 1) (W.st t) ih = 1 := f4; omega
    · exact h
    · exact (no (by rw [h]; decide)).elim
    · exact (no (by rw [h]; decide)).elim
  have hlt : i < ih := by
    by_contra h
    have tb : ∀ q < 778, 663 ≤ q → tab [(0, 531, 0), (531, 785, 1), (785, 860, 2), (6487, 6492, 1)] q = some 1 := by decide +kernel
    have h1 := T.pot b784 (i := i) U.lt.le (a := 1) (by change W.pc t i < tlen; unfold tlen; omega) (tb _ hb.2 hb.1)
    rw [← bar1_cnt] at h1
    have h2 : ih ≠ i := fun h => by rw [h] at h784; omega
    have h3 := cntL_mono (L := barLs 1) (st := W.st t) (show ih + 1 ≤ i by omega)
    simp only [cntL, show (W.st t ih).pc ∈ barLs 1 from f3, ite_true] at h3
    have : cntL (barLs 1) (W.st t) ih = 1 := f4; omega
  have tb : ∀ q < 778, 663 ≤ q → tab [(0, 663, 0), (663, 778, 1), (778, 792, 0), (6487, 6492, 0)] q = some 1 := by decide +kernel
  have h1 := T.pot p662 (i := ih) f1.le (a := 0) (by rw [show (W.st t ih).pc = 784 from h784]; decide) (by rw [show (W.st t ih).pc = 784 from h784]; decide)
  have h2 := T.pot p662 (i := i) U.lt.le (a := 1) (by change W.pc t i < tlen; unfold tlen; omega) (tb _ hb.2 hb.1)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
  have h3 := T.cnt_mono (K := 662) hlt.le
  obtain ⟨i2, l1, l2, l3⟩ := visit_no (st := W.st t) (K := 777) (n := trn W t i) (i := ih) (by unfold trn; omega)
  exact (turn_gone TN U ⟨rfl, rfl⟩ f5 c1 l1 l2 l3).path h8
end World
end Lachesis.MegaMoeEightGpus
