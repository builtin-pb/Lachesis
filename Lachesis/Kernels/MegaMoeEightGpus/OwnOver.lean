import Kernels.MegaMoeEightGpus.OwnPull

/-! # A turn's end: what was copied out is over, and all lanes have heard so

Line 776, where a lane adds its row to the tile's count, is behind the meeting 761, and before that every lane has waited for the copies that it started: so whatever its warp stored or copied in the turn is before the addition. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem grp_ok : line 758 = (none, .groupCommit true) ∧ line 760 = (none, .asyncWait (.group true 0)) ∧ Warp.succs 757 (line 757).1 (line 757).2 = [758] ∧ headOf 761 ≤ 760 ∧ headOf 757 = 722 := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- A line that always has its step, and records one event, has it once the thread is past. -/
theorem past_mark {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) {i' : Instr Nat} {y : Ev Loc} (hl : line (W.pc t i) = (none, i')) (hs : ∀ told pick, i'.step (env k t) (W.st t i) told pick = some (⟨[[y]], []⟩, (W.st t i).adv)) : ∃ e, W.H.ev e = .own t (t, i) 0 y := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hv := N.takes (N.valid_of hl (hs ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl hv
  rw [hs] at h7
  have hrc := (Prod.mk.inj (Option.some.inj h7)).1.symm
  exact hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all t i 0 0 = some y)

/-- How often a lane has been at the turn's meeting 761: once more than turns behind it. -/
theorem end_cnt {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hl : W.pc t i < 778) : cnt (W.st t) 761 i = trn W t i + if W.pc t i < 762 then 0 else 1 := by
  have T := W.way t
  have tb : ∀ q < 778, tab [(0, 762, 0), (762, 778, 1), (778, 792, 0), (6487, 6492, 0)] q = some (if q < 762 then 0 else 1 : Int) := by decide +kernel
  have := T.pot p761 hi (by change W.pc t i < tlen; unfold tlen; omega) (tb _ hl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  change (_ : Int) = if W.pc t i < 762 then 0 else 1 at this
  unfold trn; split at this <;> rename_i h <;> simp only [h, ite_true, ite_false] <;> omega

/-- **What a lane copied out is over when it comes to the turn's meeting**, by its wait for the group. -/
theorem copy_over {t : Thread k} {i J : Nat} {e0 : W.E} (hpc : W.pc t i = 757) (he : W.H.ev e0 = .own t (t, i) 0 (.issue .bulkGroup)) (hJ : J < (W.runs t).length) (hp : W.Past t J) (hJc : W.pc t J = 761) (hn : trn W t J = trn W t i) :
    i < J - 1 ∧ ∃ f, W.H.ev f = .own t (t, J - 1) 0 (.asyncWait (.group true 0)) ∧ ∀ {w : W.E} {b : Access Loc W.E .unit}, W.H.ev w = .unit e0 b → b.op.obj = false → W.H.CompletedBy w f := by
  have T := W.way t
  have hi := ev_lt he
  obtain ⟨g1, g2, g3, g4, -⟩ := grp_ok
  have hlt : i < J := by
    by_contra h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | rfl
    · have m1 := T.cnt_mono (K := 761) (show J + 1 ≤ i from h)
      simp only [cnt, show (W.st t J).pc = 761 from hJc, ite_true] at m1
      have c1 := end_cnt (W := W) (t := t) hi.le (by omega)
      have c2 := end_cnt (W := W) (t := t) hJ.le (by omega)
      rw [ite_eq_left (by omega)] at c1 c2
      omega
    · rw [hpc] at hJc; cases hJc
  have n1 : W.pc t (i + 1) = 758 := by
    rcases T.goes hi with h | ⟨h, -⟩
    · have := T.pc_in (i := i + 1) (by omega); omega
    · rw [show (W.st t i).pc = 757 from hpc, g3] at h; exact List.mem_singleton.1 h
  obtain ⟨-, n2, -⟩ := T.at_ (q := 760) hJ.le hJc (by decide) g4 (by decide)
  have n2 : W.pc t (J - 1) = 760 := n2
  have n3 : i + 1 < J - 1 := by
    have : i + 1 ≠ J - 1 := fun h => by rw [← h, n1] at n2; cases n2
    have : i + 1 ≠ J := fun h => by rw [← h, n1] at hJc; cases hJc
    omega
  obtain ⟨c, hc⟩ := past_mark (show i + 1 < _ by omega) (hp _ (by omega)) (by rw [n1]; exact g1) (fun _ _ => rfl)
  obtain ⟨f, hf⟩ := past_mark (show J - 1 < _ by omega) (hp _ (by omega)) (by rw [n2]; exact g2) (fun _ _ => rfl)
  refine ⟨by omega, f, hf, fun {w b} hw hb => ⟨by simp [Exec.obj, Exec.acc?, hw, hb], .inr ⟨e0, .bulkGroup, ⟨by simp [Exec.issueOf, hw], by simp [Exec.asyncOp, he]⟩, ?_⟩⟩⟩
  unfold Exec.TrackedByArm
  rw [hf]
  exact ⟨.inl rfl, c, po he hc (.inl (Nat.lt_succ_self i)), ⟨_, _, _, hc⟩, po hc hf (.inl n3)⟩

/-- **A lane behind the meeting of a turn has heard all that its mates did before it.** -/
theorem end_heard {t u : Thread k} (hm : Mate u t) {i i2 j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 ≤ i) (hr : 762 ≤ W.pc t i2 ∧ W.pc t i2 < 778) :
    ∃ J, J < (W.runs u).length ∧ W.Past u J ∧ W.pc u J = 761 ∧ trn W u J = trn W t i2 ∧ ∀ {e : W.E} {i1 j1 : Nat} {y1 : Ev Loc}, W.H.ev e = .own u (u, i1) j1 y1 → W.H.tcgen05 e = false → i1 < J → W.H.BasePath e a := by
  have T := W.way t
  have hi := ev_lt ha
  obtain ⟨-, -, -, -, hs, -, hd, t777⟩ := chosen753
  obtain ⟨J, j1, j2, j3⟩ := T.since_dom hd (i := i2) (by omega) (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact hr) (by change W.pc t i2 < tlen; unfold tlen; omega)
  have e1 : trn W t J = trn W t i2 := T.cnt_same j1.le fun m m1 m2 hm => by
    rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
    · have g2 := j3 (m + 1) (by omega) m2
      rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
      · rw [g3] at g2; rcases T.code.cases with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at g2 <;> revert g2 <;> decide
      · rw [hm, turn_ends, List.mem_singleton] at g3; rw [g3] at g2; revert g2; decide
    · rw [j2] at hm; cases hm
  have hB1 : 761 ∈ [761] := .head _
  have hc : cntL [761] (W.st t) J < cntL [761] (W.st t) i := by
    have := cntL_mono (L := [761]) (st := W.st t) (show J + 1 ≤ i by omega)
    simp only [cntL, show (W.st t J).pc ∈ [761] from by rw [j2]; exact hB1, ite_true] at this; omega
  obtain ⟨iu, a0, ja, ya, b1, b2, b3, b4, b5, b6, b7, i3, b8, b9, b10, Tg⟩ := warp_heard hm hs ha ca hc
  obtain rfl : i3 = J := cntL_inj b9 (by rw [j2]; exact hB1) b10
  exact ⟨iu, b1, past_of b4, List.mem_singleton.1 b2, (Tg.cnt 777 t777).trans e1, fun h c h' => (path h b4 (.inl h') c b5).trans b6⟩

/-- **What a warp copied out in a turn is over when any of its lanes is past the turn's meeting.** -/
theorem out_over {t u : Thread k} (hm : Mate u t) {i i2 j iu : Nat} {a e0 : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (ca : W.H.tcgen05 a = false) (h2 : i2 ≤ i) (hr : 762 ≤ W.pc t i2 ∧ W.pc t i2 < 778)
    (hpc : W.pc u iu = 757) (hn : trn W u iu = trn W t i2) (h0 : W.H.ev e0 = .own u (u, iu) 0 (.issue .bulkGroup)) :
    ∃ f J, W.H.ev f = .own u (u, J) 0 (.asyncWait (.group true 0)) ∧ iu < J ∧ (∀ {w : W.E} {b : Access Loc W.E .unit}, W.H.ev w = .unit e0 b → b.op.obj = false → W.H.CompletedBy w f) ∧ W.H.BasePath f a := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := end_heard hm ha ca h2 hr
  obtain ⟨h1, f, hf, h5⟩ := copy_over hpc h0 j1 j2 j3 (j4.trans hn.symm)
  exact ⟨f, J - 1, hf, h1, h5, j5 hf (by unfold Exec.tcgen05; rw [hf]) (by omega)⟩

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
theorem add_plain {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 776) : W.H.tcgen05 a = false :=
  plain_red ha ⟨_, by rw [hpc]; exact (rfl : line 776 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 598 64 0) [.reg 600])), .inl ⟨_, _, _, _, _, _, _, rfl⟩⟩

/-- **What a turn copies is over at the turn's add.** -/
theorem pulled_copy (TN : ToldAll W) {t u : Thread k} {i iu j : Nat} {a e0 w : W.E} {y y0 : Ev Loc} {b : Access Loc W.E .unit} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 776) (hm : Mate u t) (hu : W.pc u iu = 757) (hn : trn W u iu = trn W t i)
    (h0 : W.H.ev e0 = .own u (u, iu) 0 y0) (hw : W.H.ev w = .unit e0 b) : ∃ f, W.H.CompletedBy w f ∧ (∀ t' r k' n, W.H.ev f ≠ .own t' r k' (.asyncWait (.groupRead n))) ∧ W.H.BasePath f a := by
  obtain ⟨-, rfl, -, ls, r, w', u0, g1, g2, -, -, g5⟩ := out_events TN hu h0
  obtain ⟨f, J, f1, -, f3, f4⟩ := out_over hm ha (add_plain ha hpc) le_rfl (by rw [hpc]; decide) hu hn h0
  refine ⟨f, f3 hw ?_, ⟨fun _ _ _ _ h => ?_, f4⟩⟩
  swap
  · rw [f1] at h; cases h
  rcases g5 hw with rfl | rfl
  · rw [g1] at hw; cases hw; rfl
  · rw [g2] at hw; cases hw; rfl

/-- The turn's plain stores are stores, before its meeting. -/
theorem pullSt_lines : (pullSt.all fun p => (match line p with | (none, .st ..) => true | _ => false) && Nat.blt p 761 && Nat.ble 544 p) = true := by decide +kernel
/-- **What a turn stores comes before its add.** -/
theorem pulled {t u : Thread k} {i iu j ju : Nat} {a e : W.E} {y ye : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 776) (hm : Mate u t) (hu : W.pc u iu ∈ pullSt) (hn : trn W u iu = trn W t i) (he : W.H.ev e = .own u (u, iu) ju ye) : W.H.BasePath e a := by
  have hiu := ev_lt he
  have h := List.all_eq_true.1 pullSt_lines _ hu
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := end_heard hm ha (add_plain ha hpc) le_rfl (by rw [hpc]; decide)
  refine j5 he (plain_red he ?_) ?_
  · split at h1
    · rename_i hl; exact ⟨_, hl, .inr ⟨_, _, _, _, _, rfl⟩⟩
    · cases h1
  have U := W.way u
  by_contra hc
  have hne : J ≠ iu := fun h => by rw [h] at j3; omega
  have m1 := U.cnt_mono (K := 761) (show J + 1 ≤ iu by omega)
  simp only [cnt, show (W.st u J).pc = 761 from j3, ite_true] at m1
  have c1 := end_cnt (W := W) (t := u) hiu.le (by omega)
  have c2 := end_cnt (W := W) (t := u) j1.le (by omega)
  rw [ite_eq_left (by omega)] at c1 c2
  omega
end World
end Lachesis.MegaMoeEightGpus
