import Kernels.MegaMoeEightGpus.LoadQ
import Kernels.MegaMoeEightGpus.StageJ

/-! # Every byte that the matrix unit takes was filled before, and the uses of a byte are ordered -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem put_loads : ∀ x ∈ putCp, ∀ r < 2, tab (loadsOf (if x.2 = 2 then 6 else if x.2 = 0 ∨ x.2 = 3 ∨ x.2 = 4 then 4 else 5) r).T x.1 = some 0 := by decide +kernel
theorem take_loads : ∀ x ∈ takeL, tab (loadsOf 6 0).T x.1 = some 0 := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem take_mem {c g : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) : W.H.Reads e ∧ ¬W.H.Writes e ∧ W.H.obj e = false ∧ W.H.strong e = false ∧ ∀ l, W.H.In e l → ∃ o, l = sm k c o := by
  obtain ⟨o, v, h, -⟩ := T.op
  exact ⟨by simp [Exec.Reads, Exec.acc?, T.ev, h, Op.reads], by simp [Exec.Writes, Exec.acc?, T.ev, h, Op.writes], by simp [Exec.obj, Exec.acc?, T.ev, h, Op.obj], by simp [Exec.strong, Exec.scope?, Exec.acc?, T.ev, h, Op.scope?], fun l hl => T.fp l (by unfold Exec.In at hl; rwa [fp_unit_lone T.ev fun l hl => by obtain ⟨o, rfl⟩ := T.fp l hl; infer_instance] at hl)⟩

/-- An access of block `c`'s shared memory by the asynchronous proxy: done there, by the array's own address. -/
def Px (W : World k C) (c : Nat) (e : W.E) : Prop := W.H.proxy e = .async ∧ W.H.ctaOf e = (k.κ.val, c) ∧ W.H.address e = some 0
theorem Px.cause {c : Nat} {x y : W.E} (a : Px W c x) (b : Px W c y) (hne : x ≠ y) (h : W.H.BaseCause x y) : W.H.Cause x y := .inl (h.one_proxy hne (a.1.trans b.1.symm) (.inr (a.2.1.trans b.2.1.symm)) (a.2.2.trans b.2.2.symm))

/-- A unit's work in one block's shared memory is done there. -/
theorem unit_cta {c o : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {y : Ev Loc} {b : Access Loc W.E .unit} (he : W.H.ev e = .unit i0 b) (hi : W.H.ev i0 = .own t (t, i) 0 y) (hf : ∀ l ∈ b.fp, ∃ o, l = sm k c o) (hl : W.H.In e (sm k c o)) : (W.H.ctaOf e = (k.κ.val, c) ∧ W.H.address e = some 0) ∧ (b.fp.all (W.H.space · != .tmem)) = true := by
  refine ⟨?_, List.all_eq_true.2 fun l h => ?_⟩
  · cases hb : b.fp with
    | nil => have := (in_unit he).1 hl; rw [hb] at this; cases this
    | cons l ls =>
      obtain ⟨o', rfl⟩ := hf l (by rw [hb]; exact List.mem_cons_self ..)
      refine ⟨cta_unit he hi hb, ?_⟩
      unfold Exec.address; rw [he]
      change (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address b.fp = some 0
      rw [hb, sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
  · obtain ⟨o', rfl⟩ := hf l h
    rw [(home_sm W c o').2]; rfl

theorem fill_px {c j g o : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (hl : W.H.In e (sm k c o)) : Px W c e := by
  obtain ⟨h1, h2⟩ := unit_cta F.ev F.issue F.fp hl
  refine ⟨?_, h1⟩
  unfold Exec.proxy
  rcases F.op with ⟨q, h⟩ | h <;> simp only [F.ev, h, h2] <;> simp [Exec.asyncOp, F.issue, Op.operand?, Op.obj, AsyncOp.asyncProxy, AsyncOp.bulk]

theorem take_px {c g o : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hl : W.H.In e (sm k c o)) : Px W c e := by
  obtain ⟨h1, h2⟩ := unit_cta T.ev T.issue T.fp hl
  refine ⟨?_, h1⟩
  obtain ⟨op, v, h, h3⟩ := T.op
  have h4 : ((some op : Option AsyncOperand) matches some (.map ..)) = false := by cases op <;> first | rfl | exact absurd rfl (h3 _)
  unfold Exec.proxy
  rcases T.kind with ⟨x, y, ws, h5⟩ | ⟨x, h5⟩ <;> cases op <;> first | exact absurd rfl (h3 _) | (simp only [T.ev, h, h2]; simp [Exec.asyncOp, T.issue, h5, Op.operand?, Op.obj, AsyncOp.asyncProxy, AsyncOp.bulk, AsyncOp.tcgen05, AsyncOp.committed])

/-- The bytes of a stage are its own. -/
theorem one_stage {j j' s s' n n' o : Nat} (h : 3 ≤ j ∧ j ≤ 6) (h' : 3 ≤ j' ∧ j' ≤ 6) (hs : s < 6) (hs' : s' < 6) (hn : n ≤ stLen j) (hn' : n' ≤ stLen j') (a1 : stOff j s ≤ o) (a2 : o < stOff j s + n) (b1 : stOff j' s' ≤ o) (b2 : o < stOff j' s' + n') : j = j' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  by_cases hj : j = j'
  · subst hj
    refine ⟨rfl, ?_⟩
    interval_cases j <;> simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] at *
    · rw [show s = (o - 47104) / 12288 by omega]; omega
    · rw [show s = (o - 219136) / 1024 by omega]; omega
    · rw [show s = (o - 120832) / 16384 by omega]; omega
    · rw [show s = (o - 225280) / 512 by omega]; omega
  · exfalso
    interval_cases j <;> interval_cases j' <;> first | exact hj rfl | (simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] at *; omega)

/-- A byte is in one stage. -/
theorem in_one {c c' g g' j j' o : Nat} (h : 3 ≤ j ∧ j ≤ 6) (h' : 3 ≤ j' ∧ j' ≤ 6) (a : W.InStage c g j o) (b : W.InStage c' g' j' o) : j = j' ∧ g % 6 = g' % 6 := by
  obtain ⟨a1, a2⟩ := in_stage W h a
  obtain ⟨b1, b2⟩ := in_stage W h' b
  exact one_stage h h' (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) le_rfl le_rfl a1 a2 b1 b2

/-- **Two uses of a byte of the stages, one of which writes, are ordered**, but for those of one unit. -/
theorem uses_ordered (TN : Sums W) (TA : ToldAll W) {a b : W.E} {c o : Nat} (hne : a ≠ b) (hw : W.H.Writes a) (hla : W.H.In a (sm k c o)) (hlb : W.H.In b (sm k c o)) (hsu : ¬W.H.SameUnit a b)
    (ha : UseL W c o a) (hb : UseL W c o b) :
    W.H.Cause a b ∨ W.H.Cause b a := by
  obtain ⟨j, hj, ⟨t, i, i0, b0, g, r1, F⟩ | ⟨t, i, δ, g, i0, b0, x, -, T⟩⟩ := ha
  swap
  · exact absurd hw (take_mem T).2.1
  have pa := fill_px F hla
  obtain ⟨j', hj', ⟨t', i', i0', b1, g', q1, F'⟩ | ⟨t', i', δ, g', i0', b1, x, q1, T⟩⟩ := hb
  · have pb := fill_px F' hlb
    obtain ⟨rfl, hs⟩ := in_one hj hj' r1 q1
    rcases Nat.lt_trichotomy g g' with h | rfl | h
    · exact .inl (pa.cause pb hne (fill_fill TN TA F F' h hs))
    · exact absurd (fill_same TN TA F F') hsu
    · exact .inr (pb.cause pa hne.symm (fill_fill TN TA F' F h hs.symm))
  · have pb := take_px T hlb
    obtain ⟨rfl, hs⟩ := in_one hj hj' r1 q1
    rcases Nat.lt_or_ge g' g with h | h
    · exact .inr (pb.cause pa hne.symm (take_fill TN TA T F h hs.symm))
    · exact .inl (pa.cause pb hne (fill_take TN TA F T h hs))

/-- A byte of a stage has its fill in each step whose word is full. -/
theorem stage_filled (TN : Sums W) (TA : ToldAll W) {c j g o m : Nat} {q : W.E} (hq : (stageP W).wait ⟨true, c, g % 6⟩ m q) (hm : g / 6 < m) (hj : 3 ≤ j ∧ j ≤ 6) (h1 : W.InStage c g j o) :
    ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j g x t i i0 b ∧ W.H.In x (sm k c o) := by
  obtain ⟨a, h4, -, -⟩ := (((stage_ruled TN).good W.ha q).wait hq).reached (g / 6) hm (slotOf c j) (by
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
  obtain ⟨ls, ld', lf, u0, u1, k8, -, k9, -⟩ := put_rec TN hx k2 k1 hr (hit_valid k7 hr) (g := g) (by omega)
  rw [k5] at k9
  have hin := (k9 (sm k c o)).2 ⟨o, rfl, h1⟩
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
  have own0 : ownAt W.X.all t i 0 0 = some (.issue .bulkMb) := (own_of hr).2 (by rw [k8]; rfl)
  have mk : ∀ {jx : Nat} {b0 : Access Loc Nat .unit}, ((W.runs t)[i].unit[0]?).bind (·[jx]?) = some b0 → sm k c o ∈ b0.fp → (b0.op = .copy 0 ∨ b0.op = .write .weak 0) → (∀ l ∈ b0.fp, l ∈ ld' ∨ l ∈ lf) →
      ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j' g x t i i0 b ∧ W.H.In x (sm k c o) := fun {jx b0} e1 e2 e3 e4 => by
    obtain ⟨x, i1, b1, g1, g2, name', g3⟩ := W.X.units hi0 hr e1 own0
    obtain rfl : i1 = i0 := own_one hr (by rw [k8]; rfl : (W.runs t)[i].own[0]? = some [.issue .bulkMb]) g2 hi0
    obtain ⟨g4, g5⟩ := Access.mk.inj g3
    refine ⟨x, t, i, i1, b1, ⟨hi0, g1, hx, k5, by omega, ?_, fun l hl => ?_⟩, (in_unit g1).2 (g4 ▸ e2)⟩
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

/-- **A stage has the same bytes in both blocks of a pair**, once both have been told of the round. -/
theorem stage_pair (TN : Sums W) {c c' g : Nat} (hc : ld c = ld c') (h : Told7 W c (turnOf W c g)) (h' : Told7 W c' (turnOf W c' g)) (j o : Nat) : W.InStage c g j o ↔ W.InStage c' g j o := by
  obtain ⟨e, -, -⟩ := turn_pair TN hc h h' (round_in (len_pos W c) g).2 (round_in (len_pos W c') g).2
  rw [← e] at h'
  generalize hn : turnOf W c g = n at e h h'
  have all : ∀ {c}, Told7 W c n → ∀ x < 8, ∃ z, W.Posted c n x z := fun h x hx => by
    obtain ⟨z, u, iu, a1, a2, a3, a4, a5, a6, T, tm, a7, a8, a9⟩ := h n le_rfl
    have := List.getElem?_eq_getElem (l := T) (i := x) (by rw [row_len a7]; exact hx)
    exact ⟨_, u, iu, a1, a2, a3, a4, a5, a6, T, _, a7, this, rfl⟩
  have same : ∀ x < 8, ∃ z, W.Posted c n x z ∧ W.Posted c' n x z := fun x hx => by
    obtain ⟨z, h1⟩ := all h x hx
    obtain ⟨z', h2⟩ := all h' x hx
    exact ⟨z, h1, by rw [post_pair TN h1 h2 hc]; exact h2⟩
  obtain ⟨y, y1, y2⟩ := same 0 (by decide)
  obtain ⟨r, r1, r2⟩ := same 5 (by decide)
  have e1 : halfAt W c n ↔ halfAt W c' n := (half_iff y1).trans (half_iff y2).symm
  have e2 : rowsAt W c n = rowsAt W c' n := by
    by_cases hr : 1 ≤ r ∧ r ≤ 192
    · rw [rowsAt_eq hr.1 hr.2 r1, rowsAt_eq hr.1 hr.2 r2]
    · have no : ∀ {c}, W.Posted c n 5 r → rowsAt W c n = 1 := fun h => by
        unfold rowsAt
        exact dite_eq_right fun ⟨r', q1, q2, q3⟩ => hr (posted_one h q3 ▸ ⟨q1, q2⟩)
      rw [no r1, no r2]
  unfold InStage tileB
  rw [hn, ← e, e1, e2]

/-- **Who fills or takes in a step has been told of its round.** -/
theorem fill_told {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) : Told7 W c (turnOf W c g) := by
  obtain ⟨-, a1, n, g', a2, a3, a4⟩ := act_round (puts_act _ F.line).1 (ev_lt F.issue) (past_of F.issue) rfl
  obtain rfl : g' = g := by have := F.step; omega
  rw [← F.cta, a4]
  refine told7 a1 (ev_lt F.issue).le (past_of F.issue) ((by decide : ∀ x ∈ putCp, x.1 < tlen) _ F.line) ?_ a2
  have hw := (full_role (puts_full _ F.line).1 (ev_lt F.issue) (past_of F.issue) rfl).2.2.1
  have := put_loads _ F.line (rk t) (rk_lt t)
  rwa [← hw] at this
theorem take_told {c g : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) : Told7 W t.1 (turnOf W t.1 g) := by
  obtain ⟨n, g', a2, a3, a4, -⟩ := take_step T.line (ev_lt T.issue) (past_of T.issue) T.who.1 T.who.2.1
  obtain rfl : g' = g := by have := T.step; omega
  rw [a4]
  refine told7 ⟨by rw [T.who.1]; decide, by rw [T.who.1]⟩ (ev_lt T.issue).le (past_of T.issue) ((by decide : ∀ x ∈ takeL, x.1 < tlen) _ T.line) ?_ a2
  rw [T.who.1, T.who.2.1]; exact take_loads _ T.line

/-- **What the matrix unit takes was filled in that step.** -/
theorem take_covered (TN : Sums W) (TA : ToldAll W) {c j g o : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hj : 3 ≤ j ∧ j ≤ 6) (h1 : W.InStage t.1 g j o) :
    ∃ (x : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit), Fills W c j g x t i i0 b ∧ W.H.In x (sm k c o) ∧ W.H.BaseCause x e := by
  obtain ⟨w1, w2, w3⟩ := T.who
  obtain ⟨jq, q, oq, sq, vq, h3, h4, -, -, h5, h6⟩ := stage_there TN ⟨by omega, by omega⟩ T.issue (n := g) (by rw [T.step]; omega)
  have hc : t.1.val = ld c := by unfold rk ld at *; omega
  rw [w1, hc] at h6
  have hq : ∃ m q', (stageP W).wait ⟨true, c, g % 6⟩ m q' ∧ g / 6 < m := by
    by_cases hc2 : c % 2 = 0
    · rw [show ld c = c by unfold ld; omega] at h6
      exact ⟨_, q, h6, by simp only [lapW, ite_true]; omega⟩
    · obtain ⟨q', h7, -⟩ := relay_on TN (m := g / 6) h6 (by unfold ld; omega)
      rw [show ld c + 1 = c by unfold ld; omega] at h7
      exact ⟨_, q', h7, by omega⟩
  obtain ⟨m, q', h7, h8⟩ := hq
  have hb : W.InStage c g j o := by
    -- the fill of the stage's first byte says that the block has been told
    obtain ⟨x, u, iu, i1, b1, F, -⟩ := stage_filled TN TA h7 h8 (o := stOff j (g % 6)) hj ⟨le_rfl, by split <;> [have := (tileB_in W c (turnOf W c g)).1; have := (stOff_eq hj 0).2.2.2.1] <;> omega, fun h _ => by subst h; simp only [stOff, Nat.beq, Bool.cond_true, Bool.cond_false]; omega⟩
    exact (stage_pair TN w3 (take_told T) (fill_told F) j o).1 h1
  obtain ⟨x, u, iu, i1, b1, F, hin⟩ := stage_filled TN TA h7 h8 hj hb
  exact ⟨x, u, iu, i1, b1, F, hin, fill_take TN TA F T le_rfl rfl⟩

/-- A byte is filled once in a step. -/
theorem fill_one (TN : Sums W) (TA : ToldAll W) {c j g o : Nat} {e e' i0 i0' : W.E} {t t' : Thread k} {i i' : Nat} {b b' : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) (F' : Fills W c j g e' t' i' i0' b') (hl : W.H.In e (sm k c o)) (hl' : W.H.In e' (sm k c o)) (ho : o < 229376) : e = e' := by
  obtain ⟨i1, h1, h2⟩ := fill_same TN TA F F'
  have e1 : i0 = i1 := by simpa [Exec.issueOf, F.ev] using h1
  have e2 : i0' = i1 := by simpa [Exec.issueOf, F'.ev] using h2
  obtain rfl : i0' = i0 := e2.trans e1.symm
  obtain ⟨rfl, rfl⟩ : t' = t ∧ i' = i := by have := F'.issue.symm.trans F.issue; cases this; exact ⟨rfl, rfl⟩
  have hil := ev_lt F.issue
  have hr := List.getElem?_eq_getElem hil
  obtain ⟨ls, ld', lf, u0, u1, k1, -, -, k4⟩ := put_rec TN F.line (ev_lt F.issue) (past_of F.issue) hr (valid_ev TA F.issue) F.step
  have wr : ∀ {j : Nat} {e : W.E} {b : Access Loc W.E .unit}, Fills W c j g e t' i' i0' b → b.op.writes = true := fun F => by rcases F.op with ⟨q, h⟩ | h <;> rw [h] <;> rfl
  have at_ : ∀ {u m : Nat} {a : Access Loc Nat .unit}, ((W.runs t')[i'].unit[u]?).bind (·[m]?) = some a → sm k c o ∈ a.fp → a.op.writes = true → u = 0 ∧ (m = 1 ∧ sm k c o ∈ ld' ∨ m = 3 ∧ sm k c o ∈ lf) := fun {u m a} h h3 h4 => by
    rw [k1] at h
    match u, h with
    | u + 1, h => simp at h
    | 0, h =>
      refine ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero, Option.bind_some] at h
      match m, h with
      | 0, h => simp at h; subst h; cases h4
      | 1, h => simp at h; subst h; exact .inl ⟨rfl, h3⟩
      | 2, h => simp at h; subst h; exfalso; have := (mem_mb.1 (show sm k c o ∈ mb k _ _ from h3)).2; omega
      | 3, h =>
        by_cases hx : lf.isEmpty = true
        · simp [hx] at h
        · simp [hx] at h; subst h; exact .inr ⟨rfl, h3⟩
      | m + 4, h =>
        by_cases hx : lf.isEmpty = true
        · simp [hx] at h
        · simp [hx] at h
  refine unit_one F.ev F'.ev F.issue F'.issue hr fun {u1 j1 u2 j2 a1 a2} g1 g2 f1 f2 w1 w2 => ?_
  have m1 : sm k c o ∈ a1.fp := by rw [f1]; exact (in_unit F.ev).1 hl
  have m2 : sm k c o ∈ a2.fp := by rw [f2]; exact (in_unit F'.ev).1 hl'
  obtain ⟨rfl, h3⟩ := at_ g1 m1 (w1.trans (wr F))
  obtain ⟨rfl, h4⟩ := at_ g2 m2 (w2.trans (wr F'))
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h4 (k4 _ h3)
  · exact absurd h3 (k4 _ h4)
  · exact ⟨rfl, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
