import Kernels.MegaMoe.LoadQ

/-! # Every byte that the matrix unit takes was filled before, and the uses of a byte are ordered -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

theorem take_mem {c g : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) : W.H.Reads e ∧ ¬W.H.Writes e ∧ W.H.obj e = false ∧ W.H.strong e = false ∧ ∀ l, W.H.In e l → ∃ o, l = sm c o := by
  obtain ⟨o, v, h, -⟩ := T.op
  exact ⟨by simp [Exec.Reads, Exec.acc?, T.ev, h, Op.reads], by simp [Exec.Writes, Exec.acc?, T.ev, h, Op.writes], by simp [Exec.obj, Exec.acc?, T.ev, h, Op.obj], by simp [Exec.strong, Exec.scope?, Exec.acc?, T.ev, h, Op.scope?], fun l hl => T.fp l (by simpa [Exec.In, Exec.fp, T.ev] using hl)⟩

/-- A unit's work in one block's shared memory is done there. -/
theorem unit_cta {c o : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {y : Ev Loc} {b : Access Loc W.E .unit} (he : W.H.ev e = .unit i0 b) (hi : W.H.ev i0 = .own t (t, i) 0 y) (hf : ∀ l ∈ b.fp, ∃ o, l = sm c o) (hl : W.H.In e (sm c o)) : W.H.ctaOf e = c ∧ (b.fp.all (W.H.space · != .tmem)) = true := by
  refine ⟨?_, List.all_eq_true.2 fun l h => ?_⟩
  · cases hb : b.fp with
    | nil => simp [Exec.In, Exec.fp, he, hb] at hl
    | cons l ls =>
      obtain ⟨o', rfl⟩ := hf l (by rw [hb]; exact List.mem_cons_self ..)
      exact cta_unit he hi hb
  · obtain ⟨o', rfl⟩ := hf l h
    rw [(home_sm W c o').2.1]; rfl

theorem fill_px {c j g o : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (hl : W.H.In e (sm c o)) : W.H.proxy e = .async ∧ W.H.ctaOf e = c := by
  obtain ⟨h1, h2⟩ := unit_cta F.ev F.issue F.fp hl
  refine ⟨?_, h1⟩
  unfold Exec.proxy
  rcases F.op with ⟨q, h⟩ | h <;> simp only [F.ev, h, h2] <;> simp [Exec.asyncOp, F.issue, Op.operand?, Op.obj, AsyncOp.asyncProxy, AsyncOp.bulk]

theorem take_px {c g o : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hl : W.H.In e (sm c o)) : W.H.proxy e = .async ∧ W.H.ctaOf e = c := by
  obtain ⟨h1, h2⟩ := unit_cta T.ev T.issue T.fp hl
  refine ⟨?_, h1⟩
  obtain ⟨op, v, h, h3⟩ := T.op
  have h4 : ((some op : Option AsyncOperand) matches some (.map ..)) = false := by cases op <;> first | rfl | exact absurd rfl (h3 _)
  unfold Exec.proxy
  rcases T.kind with ⟨x, y, ws, h5⟩ | ⟨x, h5⟩ <;> cases op <;> first | exact absurd rfl (h3 _) | (simp only [T.ev, h, h2]; simp [Exec.asyncOp, T.issue, h5, Op.operand?, Op.obj, AsyncOp.asyncProxy, AsyncOp.bulk, AsyncOp.tcgen05, AsyncOp.committed])

/-- The bytes of a stage are its own. -/
theorem one_stage {j j' s s' n n' o : Nat} (h : 3 ≤ j ∧ j ≤ 6) (h' : 3 ≤ j' ∧ j' ≤ 6) (hs : s < 5) (hs' : s' < 5) (hn : n ≤ stLen j) (hn' : n' ≤ stLen j') (a1 : stOff j s ≤ o) (a2 : o < stOff j s + n) (b1 : stOff j' s' ≤ o) (b2 : o < stOff j' s' + n') : j = j' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  by_cases hj : j = j'
  · subst hj
    refine ⟨rfl, ?_⟩
    interval_cases j <;> simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] at *
    · rw [show s = (o - 37888) / 15360 by omega]; omega
    · rw [show s = (o - 196608) / 1024 by omega]; omega
    · rw [show s = (o - 114688) / 16384 by omega]; omega
    · rw [show s = (o - 201728) / 512 by omega]; omega
  · exfalso
    interval_cases j <;> interval_cases j' <;> first | exact hj rfl | (simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] at *; omega)

/-- **Two uses of a byte of the stages, one of which writes, are ordered**, but for those of one unit. -/
theorem uses_ordered (TN : Totals W N) {a b : W.E} {c o : Nat} (hne : a ≠ b) (hw : W.H.Writes a) (hla : W.H.In a (sm c o)) (hlb : W.H.In b (sm c o)) (hsu : W.H.SameUnit a b → (W.H.operand? b).any (· != .acc))
    (ha : ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 b g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g a t i i0 b) ∨ ∃ t i δ g i0 b x, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g a t i δ i0 b x)
    (hb : ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 e g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g b t i i0 e) ∨ ∃ t i δ g i0 e x, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g b t i δ i0 e x) :
    W.H.Cause a b ∨ W.H.Cause b a := by
  have rng : ∀ {j}, j ∈ [3, 4, 5, 6] → 3 ≤ j ∧ j ≤ 6 := fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  obtain ⟨j, hj, ⟨t, i, i0, b0, g, r1, r2, F⟩ | ⟨t, i, δ, g, i0, b0, x, -, -, -, T⟩⟩ := ha
  swap
  · exact absurd hw (take_mem T).2.1
  have pa := fill_px F hla
  have bj := (W.bytes_upd (c := c) (g := g) (rng hj)).2.2.1
  obtain ⟨j', hj', ⟨t', i', i0', b1, g', q1, q2, F'⟩ | ⟨t', i', δ, g', i0', b1, x, q1, q2, -, T⟩⟩ := hb
  · have pb := fill_px F' hlb
    obtain ⟨rfl, hs⟩ := one_stage (rng hj) (rng hj') (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) bj (W.bytes_upd (rng hj')).2.2.1 r1 r2 q1 q2
    rcases Nat.lt_trichotomy g g' with h | rfl | h
    · exact .inl (.inl ((fill_fill TN F F' h hs).one_proxy hne (pa.1.trans pb.1.symm) (.inr (pa.2.trans pb.2.symm))))
    · exact absurd (fill_same TN F F') (not_unit hsu (fill_mem F').1)
    · exact .inr (.inl ((fill_fill TN F' F h hs.symm).one_proxy hne.symm (pb.1.trans pa.1.symm) (.inr (pb.2.trans pa.2.symm))))
  · have pb := take_px T hlb
    obtain ⟨rfl, hs⟩ := one_stage (rng hj) (rng hj') (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) bj (W.bytes_upd (rng hj')).2.2.1 r1 r2 q1 q2
    rcases Nat.lt_or_ge g' g with h | h
    · exact .inr (.inl ((take_fill TN T F h hs.symm).one_proxy hne.symm (pb.1.trans pa.1.symm) (.inr (pb.2.trans pa.2.symm))))
    · exact .inl (.inl ((fill_take TN F T h hs).one_proxy hne (pa.1.trans pb.1.symm) (.inr (pa.2.trans pb.2.symm))))

theorem put_lines : ∀ x ∈ fullL, 3 ≤ x.2 → x ∈ putCp := by decide

/-- A byte of a stage has its fill in each step whose word is full. -/
theorem filled (TN : Totals W N) {c j g o m : Nat} {q : W.E} (hq : (stageP W).wait ⟨true, c, g % 5⟩ m q) (hm : g / 5 < m) (hj : 3 ≤ j ∧ j ≤ 6) (h1 : stOff j (g % 5) ≤ o) (h2 : o < stOff j (g % 5) + W.bytesOf c g j) :
    ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j g x t i i0 b ∧ W.H.In x (sm c o) := by
  obtain ⟨a, h4, -, -⟩ := (((stage_ruled TN).good W.ha q).wait hq).reached (g / 5) hm (slotOf c j) (by
    simp only [stageP, ite_true, Mode.slots, slotOf]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega)
  obtain ⟨-, t, i, j', i0, k1, k2, k3, k4, ⟨k5, k6⟩, k7⟩ := arr_full.1 h4
  have hj' : j' = j := by
    unfold slotOf at k6
    by_cases hc : c % 2 = 0
    · simpa only [hc, true_or, ite_true] using k6.symm
    · have a2 : j' ≠ 2 := fun h => by rw [ite_eq_left h] at k5; apply hc; rw [k5.2]; unfold ld; omega
      simp only [hc, false_or, ite_false] at k6
      split at k6 <;> omega
  subst hj'
  rw [ite_eq_right (by omega)] at k5
  have hx := put_lines _ k3 hj.1
  have hr := List.getElem?_eq_getElem k2
  obtain ⟨ls, ld', lf, u0, u1, k8, -, k9, -⟩ := put_rec TN hx k2 k1 (hit_valid k7 hr) (g := g) (by omega)
  rw [k5] at k9
  have hin := (k9 (sm c o)).2 ⟨o, rfl, h1, h2⟩
  obtain ⟨jr, y, hroot⟩ := k7.root
  -- the issue
  have hi0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkMb) := by
    obtain ⟨i', n, rc, e1, e2, e3⟩ := own_pos hroot
    cases e1
    obtain rfl := Option.some.inj (hr.symm.trans e2)
    rw [k8] at e3
    obtain ⟨st, e4, e5⟩ := Option.bind_eq_some_iff.1 e3
    match jr, e4 with
    | 0, e4 => simp at e4; subst e4; rw [List.mem_singleton.1 (List.mem_of_getElem? e5)] at hroot; exact hroot
    | jr + 1, e4 => simp at e4
  have own0 : ownAt W.runs t i 0 0 = some (.issue .bulkMb) := (own_of hr).2 (by rw [k8]; rfl)
  have mk : ∀ {jx : Nat} {b0 : Access Loc Nat .unit}, ((W.runs t)[i].unit[0]?).bind (·[jx]?) = some b0 → sm c o ∈ b0.fp → (b0.op = .copy 0 ∨ b0.op = .write .weak 0) → (∀ l ∈ b0.fp, l ∈ ld' ∨ l ∈ lf) →
      ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j' g x t i i0 b ∧ W.H.In x (sm c o) := fun {jx b0} e1 e2 e3 e4 => by
    obtain ⟨x, i1, b1, g1, g2, name', g3⟩ := W.units hi0 hr e1 own0
    obtain rfl : i1 = i0 := own_one hr (by rw [k8]; rfl) g2 hi0
    obtain ⟨g4, g5⟩ := Access.mk.inj g3
    refine ⟨x, t, i, i1, b1, ⟨hi0, g1, hx, k5, by omega, ?_, fun l hl => ?_⟩, by simp only [Exec.In, Exec.fp, g1, g4]; exact e2⟩
    · obtain ⟨fp, op⟩ := b1
      simp only at g5 ⊢
      rcases e3 with e3 | e3 <;> rw [e3] at g5 <;> cases op <;> simp [Op.mapR] at g5 ⊢
      exact g5
    · rw [g4] at hl
      obtain ⟨o', h, -⟩ := (k9 l).1 (e4 l hl); exact ⟨o', h⟩
  rcases hin with hin | hin
  · exact mk (jx := 1) (b0 := ⟨ld', .copy 0⟩) (by rw [k8]; rfl) hin (.inl rfl) fun _ h => .inl h
  · refine mk (jx := 3) (b0 := ⟨lf, .write .weak 0⟩) ?_ hin (.inr rfl) fun _ h => .inr h
    rw [k8]
    have : lf.isEmpty = false := by cases lf <;> [cases hin; rfl]
    simp [this]

/-- The rows of a round are the pair's, so the bytes of a stage too. -/
theorem bytes_pair (TN : Totals W N) {c g j r : Nat} {x i0 : W.E} {t u : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g x t i i0 b) (hP : Posted W u.1 (g / 16) 5 r) (hc : ld u.1 = ld c) : W.bytesOf u.1 g j = W.bytesOf c g j := by
  unfold bytesOf
  split
  swap
  · rfl
  rename_i h3
  subst h3
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hpc : W.pc t i = 1518 := (by decide : ∀ x ∈ putCp, x.2 = 3 → x.1 = 1518) _ F.line rfl
  obtain ⟨n, a1, a2, a3, a4, -⟩ := token_rows TN hi hp (by rw [hpc]; decide)
  obtain ⟨n', b1, b2, b3, -⟩ := step_in hi hp (a := 1501) (b := 1534) (v := 123809) (x := 1) (by decide) (by omega) (by omega)
  have hn : n = g / 16 := by have := F.step; omega
  rw [hn, F.cta] at a2
  obtain rfl := post_pair hP a2 hc
  unfold tileB; rw [rowsAt_eq a3 a4 hP, rowsAt_eq a3 a4 a2]

/-- **What the matrix unit takes was filled in that step.** -/
theorem take_covered (TN : Totals W N) {c j g o : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hj : 3 ≤ j ∧ j ≤ 6) (h1 : stOff j (g % 5) ≤ o) (h2 : o < stOff j (g % 5) + W.bytesOf t.1 g j) (hP : Posted W t.1 (g / 16) 5 (W.ρ t i 16708)) :
    ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j g x t i i0 b ∧ W.H.In x (sm c o) ∧ W.H.BaseCause x e := by
  obtain ⟨w1, w2, w3⟩ := T.who
  obtain ⟨jq, q, oq, sq, vq, h3, h4, -, -, h5, h6⟩ := stage_there TN ⟨by omega, by omega⟩ T.issue (n := g) (by rw [T.step]; omega)
  have hc : t.1.val = ld c := by unfold rk ld at *; omega
  rw [w1, hc] at h6
  have hq : ∃ m q', (stageP W).wait ⟨true, c, g % 5⟩ m q' ∧ g / 5 < m := by
    by_cases hc2 : c % 2 = 0
    · rw [show ld c = c by unfold ld; omega] at h6
      exact ⟨_, q, h6, by simp only [lapW, ite_true]; omega⟩
    · obtain ⟨q', h7, -⟩ := relay_on TN (m := g / 5) h6 (by unfold ld; omega)
      rw [show ld c + 1 = c by unfold ld; omega] at h7
      exact ⟨_, q', h7, by omega⟩
  obtain ⟨m, q', h7, h8⟩ := hq
  have hb : W.bytesOf t.1 g j = W.bytesOf c g j := by
    -- the fill of the stage's first byte says it
    obtain ⟨x, u, iu, i1, b1, F, -⟩ := filled TN h7 h8 (o := stOff j (g % 5)) hj le_rfl (by have := (W.bytes_upd (c := c) (g := g) hj).2.1; omega)
    exact bytes_pair TN F hP w3
  rw [hb] at h2
  obtain ⟨x, u, iu, i1, b1, F, hin⟩ := filled TN h7 h8 hj h1 h2
  exact ⟨x, u, iu, i1, b1, F, hin, fill_take TN F T le_rfl rfl⟩

/-- A byte is filled once in a step. -/
theorem fill_one (TN : Totals W N) {c j g o : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' : Nat} {b b' : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (F' : Fills W c j g e' t' i' i0' b') (hl : W.H.In e (sm c o)) (hl' : W.H.In e' (sm c o)) (ho : o < 205568) : e = e' := by
  obtain ⟨i1, h1, h2⟩ := fill_same TN F F'
  have e1 : i0 = i1 := by simpa [Exec.issueOf, F.ev] using h1
  have e2 : i0' = i1 := by simpa [Exec.issueOf, F'.ev] using h2
  obtain rfl : i0' = i0 := e2.trans e1.symm
  obtain ⟨rfl, rfl⟩ : t' = t ∧ i' = i := by have := F'.issue.symm.trans F.issue; cases this; exact ⟨rfl, rfl⟩
  have hil := ev_lt F.issue
  have hr := List.getElem?_eq_getElem hil
  obtain ⟨ls, ld', lf, u0, u1, k1, -, -, k4⟩ := put_rec TN F.line (ev_lt F.issue) (past_of F.issue) (valid_ev TN F.issue) F.step
  have wr : ∀ {j : Nat} {e : W.E} {b : Access Loc W.E .unit}, Fills W c j g e t' i' i0' b → b.op.writes = true := fun F => by rcases F.op with ⟨q, h⟩ | h <;> rw [h] <;> rfl
  have at_ : ∀ {u m : Nat} {a : Access Loc Nat .unit}, ((W.runs t')[i'].unit[u]?).bind (·[m]?) = some a → sm c o ∈ a.fp → a.op.writes = true → u = 0 ∧ (m = 1 ∧ sm c o ∈ ld' ∨ m = 3 ∧ sm c o ∈ lf) := fun {u m a} h h3 h4 => by
    rw [k1] at h
    match u, h with
    | u + 1, h => simp at h
    | 0, h =>
      refine ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero, Option.bind_some] at h
      match m, h with
      | 0, h => simp at h; subst h; cases h4
      | 1, h => simp at h; subst h; exact .inl ⟨rfl, h3⟩
      | 2, h => simp at h; subst h; exfalso; have := (mem_mb.1 (show sm c o ∈ mb _ _ from h3)).2; omega
      | 3, h =>
        by_cases hx : lf.isEmpty = true
        · simp [hx] at h
        · simp [hx] at h; subst h; exact .inr ⟨rfl, h3⟩
      | m + 4, h =>
        by_cases hx : lf.isEmpty = true
        · simp [hx] at h
        · simp [hx] at h
  refine unit_one F.ev F'.ev F.issue F'.issue hr fun {u1 j1 u2 j2 a1 a2} g1 g2 f1 f2 w1 w2 => ?_
  have m1 : sm c o ∈ a1.fp := by rw [f1]; simpa only [Exec.In, Exec.fp, F.ev] using hl
  have m2 : sm c o ∈ a2.fp := by rw [f2]; simpa only [Exec.In, Exec.fp, F'.ev] using hl'
  obtain ⟨rfl, h3⟩ := at_ g1 m1 (w1.trans (wr F))
  obtain ⟨rfl, h4⟩ := at_ g2 m2 (w2.trans (wr F'))
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h4 (k4 _ h3)
  · exact absurd h3 (k4 _ h4)
  · exact ⟨rfl, rfl⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.uses_ordered
#print axioms Lachesis.MegaMoe.World.take_covered
#print axioms Lachesis.MegaMoe.World.fill_one
