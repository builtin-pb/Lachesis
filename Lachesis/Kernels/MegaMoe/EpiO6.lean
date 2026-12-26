import Kernels.MegaMoe.EpiO5

/-! # A store of one of the epilogue's bytes and a copy's read of it -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- The fence before a copy. -/
def fl (p : Nat) : Nat := bif Nat.beq p 3622 then 3621 else bif Nat.beq p 4257 then 4255 else 4894
theorem fl_ok : ∀ p ∈ rowCp, line (fl p) = (none, .fence (.proxy (.sp .shared))) ∧ headOf p ≤ fl p ∧ fl p < p ∧ tab segT (fl p) = tab segT p ∧ fl p ∉ wgLs ∧ fl p ∉ barLs 2 ∧ (List.range (p - fl p)).all (fun j => !inB (barLs 2) (fl p + j)) = true := by
  intro p hp
  simp only [rowCp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, by decide +kernel, by decide, by decide, by decide, by decide, by decide⟩
theorem cp_mem : (useL.all fun x => !Nat.beq x.2.1 7 || inB rowCp x.1) = true := by decide +kernel
theorem seg4 : ∀ p ∈ wgLs, tab segT p = some 4 → p = 4702 ∨ p = 5346 := by decide

namespace Use
variable {c o : Nat} {e e' : W.E} {t t' : Thread k} {i i' p p' kd kd' r r' : Nat} {a a' : Int}

/-- The fence before a copy is there, in the copy's place in the task; the way goes on from it to the copy's read, which it fences. -/
theorem fenced (U : Use W c o e t i p 7 r a) : ∃ (jf : Nat) (f : W.E), jf < i ∧ W.pc t jf = fl p ∧ tk W t jf = tk W t i ∧ W.H.ev f = .own t (t, jf) 0 (.fence (.proxy (.sp .shared))) ∧ W.H.BasePath f e ∧ W.H.ProxyFence f f e := by
  obtain ⟨⟨hlo, hhi⟩, i0, ls, v, h1, h2, h3⟩ := U.cp rfl
  have hm : p ∈ rowCp := by simpa using inB_iff.1 (show inB rowCp p = true by simpa using List.all_eq_true.1 cp_mem _ U.mem)
  obtain ⟨f1, f2, f3, -, -, -, f7⟩ := fl_ok p hm
  have T := W.way t
  have hl : p < len := U.pc ▸ T.pc_lt U.lt
  obtain ⟨g1, g2, g3, -⟩ := T.at_ (q := fl p) U.lt.le U.pc hl f2 f3
  have g2 : W.pc t (i - (p - fl p)) = fl p := g2
  obtain ⟨f, hf⟩ := fence_there h1 (show i - (p - fl p) < i by omega) (by rw [g2]; exact f1)
  have hiss : W.H.issueOf e = some i0 := by simp [Exec.issueOf, h2]
  have hob : W.H.obj e = false := by simp [Exec.obj, Exec.acc?, h2, Op.mapR, Op.obj]
  have hin : ∀ l, W.H.In e l → ∃ o', l = sm c o' := fun l hl => by
    unfold Exec.In at hl; simp only [Exec.fp, h2] at hl
    obtain ⟨o', ho⟩ := h3 l hl
    exact ⟨o', by rw [ho, U.cta]⟩
  have hpx : W.H.proxy e = .async := by
    have h4 : ls.all (fun l => W.H.space l != .tmem) = true := List.all_eq_true.2 fun l hl => by
      obtain ⟨o', rfl⟩ := h3 l hl
      rw [(home_sm W _ _).2.1]; rfl
    simp [Exec.proxy, h2, Exec.asyncOp, h1, Op.operand?, Op.mapR, Op.obj, AsyncOp.asyncProxy, AsyncOp.bulk]
    intro l hl hx
    have := List.all_eq_true.1 h4 l hl
    rw [hx] at this; cases this
  have hsh : ∀ l, W.H.In e l → W.H.space l = .shared ∧ W.H.home l = c := fun l hl => by
    obtain ⟨o', rfl⟩ := hin l hl; exact ⟨(home_sm W _ _).2.1, (home_sm W _ _).1⟩
  have hfc : W.H.ctaOf f = c := by rw [cta_own hf, U.cta]
  refine ⟨i - (p - fl p), f, by omega, g2, ?_, hf, ?_, ?_⟩
  · have key : ∀ n ≤ p - fl p, tk W t (i - (p - fl p) + n) = tk W t (i - (p - fl p)) := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        have h5 := (T.stretch U.lt.le U.pc hl).2 (p - fl p - n) (by omega)
        rw [show i - (p - fl p - n) = i - (p - fl p) + n by omega] at h5
        rw [← ih (by omega)]
        change cntL _ _ (i - (p - fl p) + n + 1) = _
        rw [cntL_step, ite_eq_right]; · rfl
        rw [h5]
        intro h6
        have h7 := List.all_eq_true.1 f7 n (List.mem_range.2 (by omega))
        rw [show fl p + n = p - (p - fl p - n) by omega, inB_iff.2 h6] at h7; cases h7
    have := key (p - fl p) le_rfl
    rw [show i - (p - fl p) + (p - fl p) = i by omega] at this; exact this.symm
  · exact (path hf h1 (.inl (by omega)) (by simp [Exec.tcgen05, hf]) (by simp [Exec.tcgen05, h1, AsyncOp.tcgen05, AsyncOp.committed])).trans (IssueEdge.base ⟨hob, hiss⟩)
  · have hne : W.H.fp e ≠ [] := List.ne_nil_of_mem U.on
    exact ProxyFence.shared hf hpx (by rw [ctaOf_shared hpx hsh hne, hfc]) fun l hl => by rw [hfc]; exact hsh l hl

/-- **A store before a copy, or in an earlier task, is before its read.** -/
theorem into_copy (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' 7 r' a') (hw : puts kd = true) (h : tk W t i < tk W t' i' ∨ tk W t i = tk W t' i' ∧ (wp t' - 8) / 4 = (wp t - 8) / 4 ∧ a < a') : W.H.Cause e e' := by
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  obtain ⟨j, y, h1, h2, h3⟩ := U.ordinary (pk _ U.kind.1 hw)
  obtain ⟨jf, f, g1, g2, g3, g4, g5, g6⟩ := U'.fenced
  have hm : p' ∈ rowCp := inB_iff.1 (by simpa using List.all_eq_true.1 cp_mem _ U'.mem)
  obtain ⟨-, -, -, f4, -⟩ := fl_ok p' hm
  have hb := later_in h1 g4 (U.cta.trans U'.cta.symm) U'.warp U.warp (by rw [U.pc]; exact U.seg) (a2 := a') (by rw [g2, f4]; exact U'.seg) (by rw [U.pc]; exact U.facts.2.2.2.2.1) (by rw [U.pc]; exact U.facts.2.2.2.2.2.1) h2 (by simp [Exec.tcgen05, g4]) (by
    change tk W t i < tk W t' jf ∨ tk W t i = tk W t' jf ∧ _
    rw [g3]; exact h)
  have hne : e ≠ e' := by
    rintro rfl
    obtain ⟨-, i0, ls, v, -, k2, -⟩ := U'.cp rfl
    rw [h1] at k2; cases k2
  exact .inl (ProxyPreserved.cross hne hb.reach (.inl h3) (.inr g6) g5)

/-- A copy that is done at a group wait is before a store behind that wait. -/
theorem done_copy (U' : Use W c o e' t' i' p' 7 r' a') {i0 w : W.E} (h0 : W.H.issueOf e' = some i0) (h0' : W.H.ev i0 = .own t' (t', i') 0 (.issue .bulkGroup)) {iw n : Nat} (hw : W.H.ev w = .own t' (t', iw) 0 (.asyncWait (.group true n))) (hc : W.H.CompletedBy e' w) {j : Nat} {y : Ev Loc} (h1 : W.H.ev e = .own t (t, i) j y) (h3 : W.H.proxy e = .generic) (hb : W.H.BasePath w e) : W.H.Cause e' e := by
  have hne : e' ≠ e := by
    rintro rfl
    unfold Exec.issueOf at h0; rw [h1] at h0; cases h0
  exact .inl (ProxyPreserved.cross hne hc.reach (.inr (.inr (.inr ⟨⟨i0, h0, by simp [Exec.asyncOp, h0', AsyncOp.bulk]⟩, hc, .inr fun t r k n => by rw [hw]; simp⟩))) (.inl h3) hb)

/-- **A copy is done before the next store of a byte that it reads.** -/
theorem out_of_copy (U : Use W c o e t i p kd r a) (U' : Use W c o e' t' i' p' 7 r' a') (hw : puts kd = true) (h : tk W t' i' < tk W t i ∨ tk W t' i' = tk W t i ∧ (wp t' - 8) / 4 = (wp t - 8) / 4 ∧ a' < a) : W.H.Cause e' e := by
  have pk : ∀ kd < 8, puts kd = true → kd < 7 := by decide
  have hk := pk _ U.kind.1 hw
  obtain ⟨j, y, h1, h2, h3⟩ := U.ordinary hk
  obtain ⟨hran, i0, ls, v, k1, k2, -⟩ := U'.cp rfl
  have hm : p' ∈ rowCp := inB_iff.1 (by simpa using List.all_eq_true.1 cp_mem _ U'.mem)
  have hiss : W.H.issueOf e' = some i0 := by simp [Exec.issueOf, k2]
  have hob : W.H.obj e' = false := by simp [Exec.obj, Exec.acc?, k2, Op.mapR, Op.obj]
  rcases h with h | ⟨h, hh, hlt⟩
  · obtain ⟨_, -, _, _, _, q, -, -, -, -, a3⟩ := bar_past (b := 2) (n := tk W t' i') U.lt.le U.past (late_two U.warp) h
    obtain ⟨iu, _, _, l1, l2, l3, l4, -, -, -⟩ := bar_heard a3 (Nat.lt_succ_self _) (U'.cta.trans U.cta.symm) (late_two U'.warp)
    obtain ⟨iw, -, w0, w, w1, w2, -, w3⟩ := drained k1 U'.pc hm l1 l2 l3 l4
    refine U'.done_copy hiss k1 w1 (w3 _ hiss hob) h1 h3 ?_
    refine bar_cross (b := 2) w1 h1 (U'.cta.trans U.cta.symm) (late_two U'.warp) (late_two U.warp) ?_ ?_ (by simp [Exec.tcgen05, w1]) h2
    · rw [w0]; decide
    · change tk W t' iw < tk W t i; rw [w2]; exact h
  · -- the third round's stores after the first round's copy
    obtain ⟨hlow, hhalf, -⟩ := who_low (g := (wp t' - 8) / 4) (by have := U'.warp; omega) U'.kind.2 hran
    obtain ⟨hk1, -⟩ := U'.one_kind U h
    have hk1 : false = two kd := hk1
    obtain ⟨n, h4⟩ := (U.tells hk).1 hw
    rw [← hk1] at h4
    rw [h4] at hlow hhalf
    have hlow : kd = 5 := hlow
    have hhalf : r / 5 = r' := hhalf
    subst hlow
    obtain ⟨-, -, -, p4, -, -, -, -, p9⟩ := U.facts
    obtain ⟨-, -, q3, -, -, -, -, q8, -⟩ := U'.facts
    obtain ⟨p10, p11⟩ := p9 rfl
    obtain ⟨q9, q10⟩ := q8 rfl
    have p4 : a % 2 = 1 := p4
    obtain ⟨ha, ha'⟩ : a = 5 ∧ a' = 2 := by
      have p0 := U.facts.1
      omega
    subst ha ha'
    have hp3 : p' = 3622 := by
      have : ∀ q ∈ rowCp, tab segT q = some 2 → q = 3622 := by decide
      exact this _ hm U'.seg
    obtain ⟨iu, l1, l2, l3, l4, l5, l6⟩ := heard_in h1 (U'.cta.trans U.cta.symm) hh.symm U.warp U'.warp (by rw [U.pc]; exact U.seg) (by decide)
    have l7 : W.pc t' iu = 4702 := by
      rcases seg4 _ l3 l4 with h5 | h5
      · exact h5
      · exfalso
        exact one_way rfl U'.warp U'.warp U'.lt l1 U'.past l2 (by change tk W t' i' = _; rw [h]; exact l5.symm) (by rw [U'.pc]; exact q3) (by rw [h5]; decide)
    have hT : tk W t' iu = tk W t' i' := by change cntL _ _ _ = _; rw [l5]; exact h.symm
    have hlt2 : i' < iu := by
      have h6 := same_pos rfl rfl U'.warp U'.warp U'.lt.le l1.le U'.past l2 (by rw [U'.pc]; exact U'.seg) l4 hT.symm
      by_contra hc
      have := cntL_mono (L := wgLs) (st := W.st t') (Nat.not_lt.1 hc)
      omega
    obtain ⟨iw, -, w0, w, w1, w2, w3⟩ := drained3 k1 (U'.pc.trans hp3) l1 l2 l7 hT hlt2
    refine U'.done_copy hiss k1 w1 (w3 _ hiss hob) h1 h3 ?_
    exact later_in w1 h1 (U'.cta.trans U.cta.symm) U.warp U'.warp (a1 := 4) (by rw [w0]; decide) (by rw [U.pc]; exact U.seg) (by rw [w0]; decide) (by rw [w0]; decide) (by simp [Exec.tcgen05, w1]) h2 (.inr ⟨w2.trans h, hh.symm, by decide⟩)
end Use
end Lachesis.MegaMoe.Epi
