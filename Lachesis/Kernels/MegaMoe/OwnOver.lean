import Kernels.MegaMoe.OwnRow2

/-! # A turn's end: what was copied out is over, and all lanes have heard so -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem e828 : ∀ q < len, potOk (tab [(0, 552, 0), (616, 829, 0), (829, 847, 1), (847, 852, 0), (5924, 5929, 0)]) [(828, 1), (846, -1)] q = true := tab_ok (by decide +kernel)
theorem e556 : ∀ q < len, potOk (tab [(0, 557, 0), (557, 575, 1), (616, 852, 0), (5924, 5929, 0)]) [(556, 1)] q = true := tab_ok (by decide +kernel)
theorem d556 : domOk 556 [(557, 575)] = true := by decide +kernel
theorem d828 : domOk 828 [(829, 847)] = true := by decide +kernel
theorem end_tab : (∀ q < 900, q ≤ 556 → tab [(0, 557, 0), (557, 575, 1), (616, 852, 0), (5924, 5929, 0)] q = some 0) ∧ (∀ q < 900, 616 ≤ q → q ≤ 828 → tab [(0, 552, 0), (616, 829, 0), (829, 847, 1), (847, 852, 0), (5924, 5929, 0)] q = some 0) ∧
    ∀ q < 900, 829 ≤ q → q < 847 → tab [(0, 552, 0), (616, 829, 0), (829, 847, 1), (847, 852, 0), (5924, 5929, 0)] q = some 1 := by decide +kernel
/-- The copies out, with their groups' ends, the waits for them, and the meetings behind. -/
def outGrp : List (Nat × Nat × Nat × Nat) := [(537, 538, 555, 556), (804, 805, 827, 828), (823, 824, 827, 828)]
theorem grp_ok : (outGrp.all fun (p, g, f, B) => (match line g, line f with | (none, .groupCommit true), (none, .asyncWait (.group true 0)) => true | _, _ => false) && decide (Warp.succs p (line p).1 (line p).2 = [g]) && Nat.beq g (p + 1) && Nat.beq f (B - 1) && Nat.ble (headOf B) f && Nat.blt g f && Nat.blt B len) = true ∧ syncLs [556] = true ∧ syncLs [828] = true ∧ together 846 = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- A line that always has its step, and records one event, has it once the thread is past. -/
theorem past_mark {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) {i' : Instr Nat} {y : Ev Loc} (hl : line (W.pc t i) = (none, i')) (hs : ∀ told pick, i'.step (env k d t) (W.st t i) told pick = some (⟨[[y]], []⟩, (W.st t i).adv)) : ∃ e, W.H.ev e = .own t (t, i) 0 y := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hv := N.takes (N.valid_of hl (hs ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl hv
  rw [hs] at h7
  have hrc := (Prod.mk.inj (Option.some.inj h7)).1.symm
  exact hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.runs t i 0 0 = some y)

/-- The meeting that ends a turn's copying. -/
def endB (p : Nat) : Nat := if p < 575 then 556 else 828
theorem endB_cnt {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hl : W.pc t i < len) :
    (W.pc t i ≤ 556 → cnt (W.st t) 556 i = 0) ∧ (616 ≤ W.pc t i ∧ W.pc t i ≤ 828 → cnt (W.st t) 828 i = trn W t i) ∧ (829 ≤ W.pc t i ∧ W.pc t i < 847 → cnt (W.st t) 828 i = trn W t i + 1) := by
  have T := W.way t
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := T.pot e556 hi (a := 0) hl (end_tab.1 _ (by change W.pc t i < 900; omega) h)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  · have := T.pot e828 hi (a := 0) hl (end_tab.2.1 _ (by change W.pc t i < 900; omega) h.1 h.2)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
  · have := T.pot e828 hi (a := 1) hl (end_tab.2.2 _ (by change W.pc t i < 900; omega) h.1 h.2)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega

/-- **What a lane copied out is over when it comes to the turn's meeting**, by its wait for the group. -/
theorem copy_over {t : Thread k} {i J δ : Nat} {e0 : W.E} (hx : (W.pc t i, δ) ∈ pullOut) (he : W.H.ev e0 = .own t (t, i) 0 (.issue .bulkGroup)) (hJ : J < (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = endB (W.pc t i)) (hn : trn W t J = trn W t i) :
    i < J ∧ ∃ f, W.H.ev f = .own t (t, J - 1) 0 (.asyncWait (.group true 0)) ∧ i < J - 1 ∧ W.pc t (J - 1) = endB (W.pc t i) - 1 ∧ ∀ {w : W.E} {b : Access Loc W.E .unit}, W.H.ev w = .unit e0 b → b.op.obj = false → W.H.CompletedBy w f := by
  have T := W.way t
  have hi := ev_lt he
  obtain ⟨⟨p, g, f, B⟩, hg, hpe⟩ : ∃ x ∈ outGrp, W.pc t i = x.1 := by
    simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨_, .head _, rfl⟩
    · exact ⟨_, .tail _ (.head _), rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
  have hpe : W.pc t i = p := hpe
  have hB : endB p = B := (by decide : ∀ x ∈ outGrp, endB x.1 = x.2.2.2) _ hg
  have hlow : (p < 556 ∧ B = 556) ∨ (616 ≤ p ∧ p < 828 ∧ B = 828) := (by decide : ∀ x ∈ outGrp, (x.1 < 556 ∧ x.2.2.2 = 556) ∨ (616 ≤ x.1 ∧ x.1 < 828 ∧ x.2.2.2 = 828)) _ hg
  have hG := List.all_eq_true.1 grp_ok.1 _ hg
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at hG
  obtain ⟨⟨⟨⟨⟨⟨hG, g1⟩, rfl⟩, rfl⟩, g4⟩, g5⟩, g6⟩ := hG
  split at hG
  swap
  · cases hG
  rename_i lg lf
  rw [hpe, hB] at hpc
  have hlt : i < J := by
    by_contra h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | rfl
    · have m1 := T.cnt_mono (K := B) (show J + 1 ≤ i from h)
      simp only [cnt, show (W.st t J).pc = B from hpc, ite_true] at m1
      obtain ⟨c1, c2, -⟩ := endB_cnt (W := W) (t := t) hi.le (T.pc_lt hi)
      obtain ⟨d1, d2, -⟩ := endB_cnt (W := W) (t := t) hJ.le (T.pc_lt hJ)
      rcases hlow with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
      · have := c1 (by omega); omega
      · have := c2 (by omega); have := d2 (by omega); omega
    · rw [hpe] at hpc; omega
  have n1 : W.pc t (i + 1) = p + 1 := by
    rcases T.goes hi with h | ⟨h, -⟩
    · have := T.pc_lt (i := i + 1) (by omega); omega
    · rw [show (W.st t i).pc = p from hpe, g1] at h; exact List.mem_singleton.1 h
  obtain ⟨-, n2, -⟩ := T.at_ (q := B - 1) hJ.le hpc g6 g4 (by omega)
  rw [show J - (B - (B - 1)) = J - 1 by omega] at n2
  have n2 : W.pc t (J - 1) = B - 1 := n2
  have n3 : i + 1 < J - 1 := by
    have : i + 1 ≠ J - 1 := fun h => by rw [← h, n1] at n2; omega
    have : i + 1 ≠ J := fun h => by rw [← h, n1] at hpc; omega
    omega
  obtain ⟨c, hc⟩ := past_mark (show i + 1 < _ by omega) (hp _ (by omega)) (by rw [n1]; exact lg) (fun _ _ => rfl)
  obtain ⟨f, hf⟩ := past_mark (show J - 1 < _ by omega) (hp _ (by omega)) (by rw [n2]; exact lf) (fun _ _ => rfl)
  refine ⟨hlt, f, hf, by omega, by rw [n2, hpe, hB], fun {w b} hw hb => ⟨by simp [Exec.obj, Exec.acc?, hw, hb], .inr ⟨e0, .bulkGroup, ⟨by simp [Exec.issueOf, hw], by simp [Exec.asyncOp, he]⟩, ?_⟩⟩⟩
  unfold Exec.TrackedByArm
  rw [hf]
  exact ⟨.inl rfl, c, po he hc (.inl (Nat.lt_succ_self i)), ⟨_, _, _, hc⟩, po hc hf (.inl n3)⟩

/-- **A lane behind the meeting that ends a turn has heard all that its mates did before it.** -/
theorem end_heard {t u : Thread k} (hm : Mate u t) {i i2 j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 ≤ i) (hr : 557 ≤ W.pc t i2 ∧ W.pc t i2 < 575 ∨ 829 ≤ W.pc t i2 ∧ W.pc t i2 < 847) :
    ∃ J, J < (W.runs u).length ∧ W.Past u J ∧ W.pc u J = endB (W.pc t i2) ∧ trn W u J = trn W t i2 ∧ ∀ {e : W.E} {i1 j1 : Nat} {y1 : Ev Loc}, W.H.ev e = .own u (u, i1) j1 y1 → W.H.tcgen05 e = false → i1 < J → W.H.BasePath e a := by
  have T := W.way t
  have hi := ev_lt ha
  have fin : ∀ {B : Nat}, B = endB (W.pc t i2) → syncLs [B] = true → domOk B [(B + 1, B + (if B = 556 then 19 else 19))] = true → B ≠ 846 → B < 847 → (W.pc t i2 < B + 19) → B + 1 ≤ W.pc t i2 →
      (846 < B + 19 → Warp.succs 846 (line 846).1 (line 846).2 = [847]) → B + 19 ≤ 847 →
      ∃ J, J < (W.runs u).length ∧ W.Past u J ∧ W.pc u J = endB (W.pc t i2) ∧ trn W u J = trn W t i2 ∧ ∀ {e : W.E} {i1 j1 : Nat} {y1 : Ev Loc}, W.H.ev e = .own u (u, i1) j1 y1 → W.H.tcgen05 e = false → i1 < J → W.H.BasePath e a := fun {B} hB hs hd hb1 hb2 h1 h3 h4 h5 => by
    obtain ⟨J, j1, j2, j3⟩ := T.since_dom hd (i := i2) (by omega) (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; split <;> exact ⟨h3, h1⟩) (T.pc_lt (by omega))
    have e1 : trn W t J = trn W t i2 := T.cnt_same j1.le fun m m1 m2 hm => by
      rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
      · have g1 := j3 m m1 (by omega)
        have g2 := j3 (m + 1) (by omega) m2
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, ite_self] at g1 g2
        rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
        · rw [g3] at g2; unfold len at g2; omega
        · rw [hm] at g1 g3; rw [h4 (by omega), List.mem_singleton] at g3; omega
      · exact hb1 (j2.symm.trans hm)
    have hB1 : B ∈ [B] := .head _
    have hc : cntL [B] (W.st t) J < cntL [B] (W.st t) i := by
      have := cntL_mono (L := [B]) (st := W.st t) (show J + 1 ≤ i by omega)
      simp only [cntL, show (W.st t J).pc ∈ [B] from by rw [j2]; exact hB1, ite_true] at this; omega
    obtain ⟨iu, a0, ja, ya, b1, b2, b3, b4, b5, b6, b7, i3, b8, b9, b10, Tg⟩ := warp_heard hm hs ha ca hc
    obtain rfl : i3 = J := cntL_inj b9 (by rw [j2]; exact hB1) b10
    refine ⟨iu, b1, past_of b4, (List.mem_singleton.1 b2).trans hB, (Tg.cnt 846 grp_ok.2.2.2).trans e1, fun h c h' => (path h b4 (.inl h') c b5).trans b6⟩
  rcases hr with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact fin (B := 556) (by unfold endB; rw [ite_eq_left h3]) grp_ok.2.1 (by exact d556) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  · exact fin (B := 828) (by unfold endB; rw [ite_eq_right (by omega)]) grp_ok.2.2.1 (by exact d828) (by decide) (by decide) (by omega) (by omega) (fun _ => by decide +kernel) (by decide)

/-- **What a warp copied out in a turn is over when any of its lanes is past the turn's last meeting.** -/
theorem out_over {t u : Thread k} (hm : Mate u t) {i i2 j iu δ : Nat} {a e0 : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 ≤ i) (hr : 557 ≤ W.pc t i2 ∧ W.pc t i2 < 575 ∨ 829 ≤ W.pc t i2 ∧ W.pc t i2 < 847)
    (hx : (W.pc u iu, δ) ∈ pullOut) (hn : trn W u iu = trn W t i2) (h0 : W.H.ev e0 = .own u (u, iu) 0 (.issue .bulkGroup)) :
    ∃ f J, W.H.ev f = .own u (u, J) 0 (.asyncWait (.group true 0)) ∧ iu < J ∧ 555 ≤ W.pc u J ∧ W.pc u J < 828 ∧ (∀ {w : W.E} {b : Access Loc W.E .unit}, W.H.ev w = .unit e0 b → b.op.obj = false → W.H.CompletedBy w f) ∧ W.H.BasePath f a := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := end_heard hm ha ca h2 hr
  have hiu := ev_lt h0
  have hb : 425 ≤ W.pc u iu ∧ W.pc u iu < 555 ∨ 687 ≤ W.pc u iu ∧ W.pc u iu < 827 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hE : endB (W.pc t i2) = endB (W.pc u iu) := by
    rcases hr with hr | hr <;> rcases hb with hb | hb
    · unfold endB; rw [ite_eq_left hr.2, ite_eq_left (by omega)]
    · exact (one_kind hm.symm (by have := ev_lt ha; omega) hiu ((past_of ha).mono h2) (past_of h0) ⟨by omega, hr.2⟩ ⟨hb.1, by omega⟩ hn.symm).elim
    · exact (one_kind hm hiu (by have := ev_lt ha; omega) (past_of h0) ((past_of ha).mono h2) ⟨hb.1, by omega⟩ ⟨by omega, hr.2⟩ hn).elim
    · unfold endB; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨h1, f, hf, h3, h4, h5⟩ := copy_over hx h0 j1 j2 (j3.trans hE) (j4.trans hn.symm)
  refine ⟨f, J - 1, hf, h3, ?_, ?_, h5, j5 hf (by unfold Exec.tcgen05; rw [hf]) (by omega)⟩
  · rw [h4]; unfold endB; split <;> decide
  · rw [h4]; unfold endB; split <;> decide

/-- A thread's own update or store of data is ordinary. -/
theorem plain_red {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hl : ∃ i', line (W.pc t i) = (none, i') ∧ ((∃ sm sp n m o x xs, i' = .red sm sp n m (.alu o) x xs) ∨ ∃ sm sp n x xs, i' = .st sm sp n x xs)) : W.H.tcgen05 a = false := by
  obtain ⟨i1, n, rc, h1, h2, h3⟩ := own_pos ha
  cases h1
  obtain ⟨i', hl, hi'⟩ := hl
  have N := W.nx h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have h4 := List.mem_of_getElem? h4
  have h5 := List.mem_of_getElem? h5
  rcases N.next with hv | hf
  swap
  · rw [(N.fails rfl hf).1] at h4
    rw [List.mem_singleton.1 h4, List.mem_singleton] at h5
    subst h5; unfold Exec.tcgen05; rw [ha]
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rcases hi' with ⟨sm, sp, n, m, o, x, xs, rfl⟩ | ⟨sm, sp, n, x, xs, rfl⟩
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := h
    rw [List.mem_singleton] at h4; subst h4
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h5
    unfold Exec.tcgen05; rw [ha]
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
    rw [List.mem_singleton] at h4; subst h4
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h5
    unfold Exec.tcgen05; rw [ha]
theorem add_lines : (∃ x xs, line 573 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) x xs)) ∧ (∃ x xs, line 845 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) x xs)) := ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
theorem add_plain {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) : W.H.tcgen05 a = false := by
  obtain ⟨⟨x, xs, h1⟩, x', xs', h2⟩ := add_lines
  refine plain_red ha ?_
  rcases hpc with h | h <;> rw [h]
  · exact ⟨_, h1, .inl ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · exact ⟨_, h2, .inl ⟨_, _, _, _, _, _, _, rfl⟩⟩

/-- A lane that adds its row is past the meeting. -/
theorem pulled_copy' {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) {u : Thread k} {iu : Nat} {e0 w : W.E} {y0 : Ev Loc} {b : Access Loc W.E .unit} (hm : Mate u t) (hu : W.pc u iu ∈ [537, 804, 823]) (hn : trn W u iu = trn W t i)
    (h0 : W.H.ev e0 = .own u (u, iu) 0 y0) (hw : W.H.ev w = .unit e0 b) : ∃ f, W.H.CompletedBy w f ∧ (∀ t' r k' n, W.H.ev f ≠ .own t' r k' (.asyncWait (.groupRead n))) ∧ W.H.BasePath f a := by
  obtain ⟨δ, hx⟩ : ∃ δ, (W.pc u iu, δ) ∈ pullOut := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h | h <;> rw [h]
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2048, by decide⟩
  obtain ⟨-, rfl, -, ls, ld, r, w', u0, vd, g1, g2, -, -, g5, -⟩ := out_events TN hx h0
  have ca := add_plain ha hpc
  obtain ⟨f, J, f1, -, -, -, f3, f4⟩ := out_over hm ha ca le_rfl (by rcases hpc with h | h <;> rw [h] <;> decide) hx hn h0
  refine ⟨f, f3 hw ?_, ⟨fun _ _ _ _ h => ?_, f4⟩⟩
  swap
  · rw [f1] at h; cases h
  rcases g5 hw with rfl | rfl
  · rw [g1] at hw; cases hw; rfl
  · rw [g2] at hw; cases hw; rfl
end World
end Lachesis.MegaMoe
