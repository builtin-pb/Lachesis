import Kernels.MegaMoe.CellsO
import Proofs.Kit.Matrix.Handoff

/-! # How work on the cells is let in, and how it is told to be over -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j j' c : Nat} {e f g v z i0 : W.E} {y : Ev Loc}

namespace World
theorem ep_K (hw : 8 ≤ wp t) : (lp t).K = 2918 := by unfold lp lpOf; rw [show Nat.beq (wp t) 4 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 5 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega), show Nat.beq (wp t) 6 = false from Bool.eq_false_iff.2 (fun h => by rw [Nat.beq_eq] at h; omega)]; rfl
/-- A wait's event is there once its thread is past it. -/
theorem wait_at (TN : Totals W N) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {o : Rd} {sc : Scope} {x : Nat} {a q : Src Nat} {ph : Phase} {b : LoopBody Nat} {p0 : Nat} {pos : Bool} {h0 : Option (Src Nat)} (hl : line (W.pc t i) = (none, .waitLoop o sc x a ph q b p0 pos h0)) :
    ∃ (e : W.E) (fp : List Loc) (cd : Cond) (v : Val), W.H.ev e = .own t (t, i) 1 (.acc ⟨fp, .read (.strong o sc) (.wait cd) v⟩) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.took hl (W.fine_all TN hr (hp i (Nat.lt_succ_self i)))
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨l, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨vq, -, h⟩ := h
  have h := (Prod.mk.inj (Option.some.inj h)).1
  obtain ⟨e, he⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h]; rfl) : ownAt W.runs t i 1 0 = some _)
  exact ⟨e, l, _, _, he⟩

/-- A step of `tcgen05`'s fences carries what touches Tensor Memory. -/
theorem tc_step (h : W.H.BaseCause e f) (hs : W.H.TcSync f v) (hl : ∃ l, W.H.In e l ∧ W.H.space l = .tmem) : W.H.BaseCause e v := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h1, h2.tail (.inr (.inr (.inl ⟨hs, hl⟩)))⟩

/-- **Behind a wait and its after-fence**, in the same round. -/
theorem open_own (TN : Totals W N) {w : Nat} {D : List (Nat × Nat)} (h0 : W.H.ev i0 = .own t (t, i) j y) {o : Rd} {sc : Scope} {x : Nat} {ad q : Src Nat} {ph : Phase} {b : LoopBody Nat} {p0 : Nat} {pos : Bool} {hh : Option (Src Nat)}
    (l1 : line w = (none, .waitLoop o sc x ad ph q b p0 pos hh)) (l2 : line (w + 1) = (none, .fence .tcAfter)) (l3 : headOf (w + 1) ≤ w ∧ w + 1 < len) (hD : domOk (w + 1) D = true) (hin : within D (W.pc t i) = true) (hK : within D (lp t).K = false ∧ (lp t).K ≠ w ∧ (lp t).K ≠ w + 1) :
    ∃ (jw : Nat) (e f : W.E) (fp : List Loc) (cd : Cond) (v : Val), jw + 1 < i ∧ W.pc t jw = w ∧ W.pc t (jw + 1) = w + 1 ∧ W.rnd t jw = W.rnd t i ∧ W.H.ev e = .own t (t, jw) 1 (.acc ⟨fp, .read (.strong o sc) (.wait cd) v⟩) ∧ W.H.ev f = .own t (t, jw + 1) 0 (.fence .tcAfter) := by
  have T := W.way t
  have hi := in_runs h0
  have hp := past_of h0
  obtain ⟨j, hj, hj1, hs⟩ := T.since_dom hD hi.le hin (T.pc_lt hi)
  have hj1 : W.pc t j = w + 1 := hj1
  obtain ⟨m1, m2, m3, -⟩ := T.at_ (q := w) (by omega : j ≤ (W.runs t).length) hj1 l3.2 l3.1 (by omega)
  rw [show w + 1 - w = 1 by omega] at m1 m2 m3
  obtain ⟨e, fp, cd, v, he⟩ := wait_at TN m3 (hp.mono (by omega)) ((congrArg line m2).trans l1)
  obtain ⟨f, hf⟩ := fence_there (f := .tcAfter) h0 hj ((congrArg line hj1).trans l2)
  refine ⟨j - 1, e, f, fp, cd, v, by omega, m2, by rw [show j - 1 + 1 = j by omega]; exact hj1, ?_, he, by rw [show j - 1 + 1 = j by omega]; exact hf⟩
  refine (cnt_same (by omega) fun m h1 h2 h3 => ?_).symm
  change W.pc t m = _ at h3
  rcases Nat.lt_or_ge j m with h4 | h4
  · have := hs m h4 h2.le; rw [show (W.st t m).pc = _ from h3, hK.1] at this; cases this
  · rcases Nat.lt_or_eq_of_le h4 with h5 | rfl
    · obtain rfl : m = j - 1 := by omega
      exact hK.2.1 (h3.symm.trans m2)
    · exact hK.2.2 (h3.symm.trans hj1)
/-- What let an issue of Tensor Memory's work in. -/
theorem open_at (TN : Totals W N) {w : Nat} {D : List (Nat × Nat)} {a : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue a)) (ha : a.tcgen05 = true) {o : Rd} {sc : Scope} {x : Nat} {ad q : Src Nat} {ph : Phase} {b : LoopBody Nat} {p0 : Nat} {pos : Bool} {hh : Option (Src Nat)}
    (l1 : line w = (none, .waitLoop o sc x ad ph q b p0 pos hh)) (l2 : line (w + 1) = (none, .fence .tcAfter)) (l3 : headOf (w + 1) ≤ w ∧ w + 1 < len) (hD : domOk (w + 1) D = true) (hin : within D (W.pc t i) = true) (hK : within D (lp t).K = false ∧ (lp t).K ≠ w ∧ (lp t).K ≠ w + 1) :
    ∃ (jw : Nat) (e f : W.E) (fp : List Loc) (cd : Cond) (v : Val), jw + 1 < i ∧ W.pc t jw = w ∧ W.rnd t jw = W.rnd t i ∧ W.H.ev e = .own t (t, jw) 1 (.acc ⟨fp, .read (.strong o sc) (.wait cd) v⟩) ∧ W.H.ev f = .own t (t, jw + 1) 0 (.fence .tcAfter) ∧ W.H.BasePath f i0 := by
  obtain ⟨jw, e, f, fp, cd, v, h1, h2, -, h3, h4, h5⟩ := open_own TN h0 l1 l2 l3 hD hin hK
  exact ⟨jw, e, f, fp, cd, v, h1, h2, h3, h4, h5, CausalPo.base ⟨po h5 h0 (.inl h1), by simp [Exec.allocator, Exec.acc?, h5], .inl (by simp [Exec.tcgen05, h5, h0, ha])⟩⟩

theorem line2096 : (∃ x ad q ph b p0 pos hh, line 2096 = (none, .waitLoop .relaxed .cluster x ad ph q b p0 pos hh)) ∧ line 2097 = (none, .fence .tcAfter) ∧ headOf 2097 ≤ 2096 ∧ domOk 2097 [(2098, 2331)] = true := ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, rfl, by decide +kernel, by decide +kernel⟩
theorem line2940 : (∃ x ad q ph b p0 pos hh, line 2940 = (none, .waitLoop .acquire .cta x ad ph q b p0 pos hh)) ∧ line 2941 = (none, .fence .tcAfter) ∧ headOf 2941 ≤ 2940 ∧ domOk 2941 [(2942, 4899), (4924, 5391)] = true := ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, rfl, by decide +kernel, by decide +kernel⟩

/-- The matrix unit's work comes after its wait for the accumulator to be empty. -/
theorem mat_open (TN : Totals W N) {a : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue a)) (ha : a.tcgen05 = true) (h : W.pc t i ∈ matLs) :
    ∃ (jw : Nat) (e f : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), jw + 1 < i ∧ W.pc t jw = 2096 ∧ W.rnd t jw = W.rnd t i ∧ W.H.ev e = .own t (t, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) ∧ W.H.ev f = .own t (t, jw + 1) 0 (.fence .tcAfter) ∧ W.H.BasePath f i0 := by
  obtain ⟨⟨x, ad, q, ph, b, p0, pos, hh, l1⟩, l2, l3, l4⟩ := line2096
  obtain ⟨h1, h2⟩ := solo_role (in_runs h0) (past_of h0) (List.mem_append_left _ h)
  have hl : (lp t).K = 2066 := by unfold lp lpOf; rw [h1, h2]; rfl
  obtain ⟨jw, e, f, fp, cd, v, a1, a2, a3, a4, a5, a6⟩ := open_at TN h0 ha l1 l2 ⟨l3, by decide⟩ l4 ((by decide : ∀ p ∈ matLs, within [(2098, 2331)] p = true) _ h) (by rw [hl]; decide)
  exact ⟨jw, e, f, fp, _, cd, v, a1, a2, a3, a4, a5, a6⟩
/-- A load comes after its lane's wait for the accumulator to be full. -/
theorem load_open (TN : Totals W N) {a : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue a)) (ha : a.tcgen05 = true) (h : W.pc t i ∈ tcL) (hw : 8 ≤ wp t) :
    ∃ (jw : Nat) (e f : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), jw + 1 < i ∧ W.pc t jw = 2940 ∧ W.rnd t jw = W.rnd t i ∧ W.H.ev e = .own t (t, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) ∧ W.H.ev f = .own t (t, jw + 1) 0 (.fence .tcAfter) ∧ W.H.BasePath f i0 := by
  obtain ⟨⟨x, ad, q, ph, b, p0, pos, hh, l1⟩, l2, l3, l4⟩ := line2940
  obtain ⟨jw, e, f, fp, cd, v, a1, a2, a3, a4, a5, a6⟩ := open_at TN h0 ha l1 l2 ⟨l3, by decide⟩ l4 ((by decide : ∀ p ∈ tcL, within [(2942, 4899), (4924, 5391)] p = true) _ h) (by rw [ep_K hw]; decide)
  exact ⟨jw, e, f, fp, _, cd, v, a1, a2, a3, a4, a5, a6⟩

/-- What a thread did itself before such a fence comes before it. -/
theorem to_after (h : W.H.ev e = .own t (t, i) j y) (hf : W.H.ev f = .own t (t, i') 0 (.fence .tcAfter)) (hlt : i < i') (hy : W.H.allocator e = false) : W.H.BasePath e f :=
  CausalPo.base ⟨po h hf (.inl hlt), hy, .inr (.inr (.inl (by simp [Exec.tcAfterFence, hf])))⟩

/-- **The grant comes before all work on the cells.** -/
theorem grant_work (TN : Totals W N) {a : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue a)) (ha : a.tcgen05 = true) (h : W.pc t i ∈ matLs ∨ W.pc t i ∈ tcL ∧ 8 ≤ wp t) {b : Access Loc Empty .thread} (hg : W.H.ev g = .own u (u, i') j' (.acc b)) (h1 : W.pc u i' = 146) (hc : ld u.1 = ld t.1) (he : W.H.issueOf e = some i0) (ho : W.H.obj e = false) : W.H.BaseCause g e := by
  obtain ⟨jw, q, f, fp, sm, cd, v, a1, a2, -, a4, a5, a6⟩ : ∃ (jw : Nat) (e f : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), jw + 1 < i ∧ 242 ≤ W.pc t jw ∧ W.rnd t jw = W.rnd t i ∧ W.H.ev e = .own t (t, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) ∧ W.H.ev f = .own t (t, jw + 1) 0 (.fence .tcAfter) ∧ W.H.BasePath f i0 := by
    rcases h with h | ⟨h, hw⟩
    · obtain ⟨jw, e, f, fp, sm, cd, v, a1, a2, a3⟩ := mat_open TN h0 ha h
      exact ⟨jw, e, f, fp, sm, cd, v, a1, by rw [a2]; decide, a3⟩
    · obtain ⟨jw, e, f, fp, sm, cd, v, a1, a2, a3⟩ := load_open TN h0 ha h hw
      exact ⟨jw, e, f, fp, sm, cd, v, a1, by rw [a2]; decide, a3⟩
  obtain ⟨q', it, v', c1, c2, c3⟩ := early hg h1 a4 a2 hc
  exact ((c3.path (to_after c2 a5 (by omega) (by simp [Exec.allocator, Exec.tcgen05, c2]))).path a6).path (IssueEdge.base ⟨ho, he⟩)
end World
end Lachesis.MegaMoe
