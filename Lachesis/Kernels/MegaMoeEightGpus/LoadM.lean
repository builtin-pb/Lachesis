import Kernels.MegaMoeEightGpus.LoadE
import Kernels.MegaMoeEightGpus.CellsA
import Kernels.MegaMoeEightGpus.OwnFront
import Kernels.MegaMoeEightGpus.Rooms
import Kernels.MegaMoeEightGpus.RingR
import Kernels.MegaMoeEightGpus.RingS
import Kernels.MegaMoeEightGpus.WordM

/-! # The loaders' stages in shared memory are safe -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem exit_ways : ((List.range 16).all fun w => (List.range 2).all fun r => !Nat.ble 8 w || (predR (2 * w + r) 6486).all fun p => within [(5775, 6483)] p) = true := by decide +kernel
theorem dom5774 : domOk 5774 [(5775, 6483)] = true := by decide +kernel

def earlyT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1094, 0), (1095, 1104, 0), (1211, 1227, 0), (1288, 1954, 0), (1959, 2377, 0)]
theorem early_pot : ∀ q < tlen, potOk (tab earlyT) [(5803, 1)] q = true := tab_ok (by decide +kernel)

variable {k : Job} {C : Calls} {W : World k C}

/-- **What a loader's copy brings is a number**: the tokens and their scales were stored in the rank's buffer by plain stores or came in with the rows; the weights and theirs are the host's. -/
def FedNums (W : World k C) : Prop := ∀ {c j g : Nat} {e i0 q : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}, Fills W c j g e t i i0 b → b.op = .copy q → ∃ n, W.H.rv q = .num n

namespace World

/-- The line before an exit. -/
theorem end_line {u : Thread k} {m : Nat} (hm : m < (W.runs u).length) (hp : W.Past u m) (h8 : W.pc u m = 6486) : ∃ m', m = m' + 1 ∧ W.pc u m' ∈ predR (2 * wp u + rk u) 6486 := by
  have T := W.way u
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => have := T.pc0; have := T.code.cases; have h8 : (W.st u 0).pc = 6486 := h8; omega
    | succ m => exact ⟨m, rfl⟩
  have hi : m < (W.runs u).length := by omega
  refine ⟨m, rfl, List.mem_filter.2 ⟨by rw [← h8]; exact (T.came hi (by rw [show (W.st u (m + 1)).pc = 6486 from h8]; decide) (by rw [show (W.st u (m + 1)).pc = 6486 from h8]; decide)).2, ?_⟩⟩
  rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq]
  by_cases h24 : W.pc u m < 24
  · exact .inl h24
  right
  have hl : W.pc u m < 6503 := by
    have h1 := (T.came hi (by rw [show (W.st u (m + 1)).pc = 6486 from h8]; decide) (by rw [show (W.st u (m + 1)).pc = 6486 from h8]; decide)).2
    rw [show (W.st u (m + 1)).pc = 6486 from h8] at h1
    exact (by decide +kernel : ∀ p ∈ (match cutOf 6486 with | some _ => predT 6486 | none => [6486 - 1]), p < 6503) _ h1
  have hf := fit (W := W) (t := u) (i := m) hi.le (hp.mono (by omega)) ⟨by omega, hl⟩
  rw [Bool.and_eq_true]
  refine ⟨hf.2, ?_⟩
  have hr2 : rk u < 2 := Nat.mod_lt _ (by decide)
  have := T.may_go hi (j := 2 * wp u + rk u) (by rw [hf.1.base 0 rfl]; change rk u = _; omega) (by rw [hf.1.base 284 rfl]; change wp u = _; omega)
  rwa [show (W.st u (m + 1)).pc = 6486 from h8] at this

/-- In a run that ended a thread of the epilogue exits behind its barrier with the matrix work. -/
theorem epi_exit (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) {u : Thread k} (hw : 8 ≤ wp u) : ∃ (z : W.E) (m q : Nat), W.H.ev z = .own u (u, m) q .exit ∧ 0 < cntL (barLs 9) (W.st u) m := by
  obtain ⟨z, m, q, hz, h8⟩ := exits hx ok hd u
  refine ⟨z, m, q, hz, ?_⟩
  have hm := ev_lt hz
  obtain ⟨m, rfl, h10⟩ := end_line hm (past_of hz) h8
  have h11 := List.all_eq_true.1 (List.all_eq_true.1 exit_ways (wp u) (List.mem_range.2 (W.wp_lt u))) (rk u) (List.mem_range.2 (rk_lt u))
  rw [Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_false_iff_not] at h11
  have h12 := List.all_eq_true.1 (h11.resolve_left fun h => h hw) _ h10
  have h13 : W.pc u m < tlen := by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h12
    unfold tlen; omega
  obtain ⟨j, j1, j2, -⟩ := (W.way u).since_dom dom5774 (i := m) (by omega) h12 h13
  have := cntL_mono (L := barLs 9) (st := W.st u) (show j + 1 ≤ m + 1 by omega)
  have hin : (W.st u j).pc ∈ barLs 9 := by rw [j2]; decide
  simp only [cntL, hin, ite_true] at this ⊢; omega

theorem unit_new {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) : ¬W.H.IsInit e := by rintro ⟨l, v, h'⟩; rw [h] at h'; cases h'

namespace UseL
variable {c o : Nat} {e x : W.E}

/-- **Every use is over for the epilogue** behind its barrier with the matrix work. -/
theorem over (TN : Sums W) (TA : ToldAll W) (U : UseL W c o e) {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev x = .own t (t, i) j y) (hc : t.1.val = c) (hw : 8 ≤ wp t) (h : 0 < cntL (barLs 9) (W.st t) i) (tc : W.H.tcgen05 x = false) : W.H.BaseCause e x := by
  obtain ⟨j', -, ⟨_, _, _, _, _, -, F⟩ | ⟨_, _, _, _, _, _, _, -, T⟩⟩ := U
  · exact fill_over TN TA F he hc hw h tc
  · exact take_over TN T he (by rw [hc]) hw h tc

/-- Whose record it is, and that it is no barrier's; it reads a number that is defined, or writes one. -/
theorem data (U : UseL W c o e) : W.H.Data e ∧ ¬W.H.IsInit e ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ W.H.issueOf e = some i0 ∧ (120 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ ld t.1 = ld c := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  · refine ⟨?_, unit_new F.ev, t, i, i0, _, F.issue, by simp [Exec.issueOf, F.ev], (by decide : ∀ x ∈ putCp, 120 ≤ x.1 ∧ x.1 < 6503) _ F.line, by rw [F.cta]⟩
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, F.ev, h, Op.obj, Op.scope?, Op.defined]
  · refine ⟨?_, unit_new T.ev, t, i, i0, _, T.issue, by simp [Exec.issueOf, T.ev], (by decide : ∀ x ∈ takeL, 120 ≤ x.1 ∧ x.1 < 6503) _ T.line, T.who.2.2⟩
    obtain ⟨op, v, h, -⟩ := T.op
    simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, T.ev, h, Op.obj, Op.scope?, Exec.Reads, Exec.rv, Op.rv?, Op.reads, Op.defined]
    rintro n rfl; rfl

theorem num (B : MegaMoeEightGpus.FedNums W) (U : UseL W c o e) (hw : W.H.Writes e) : ∃ n, W.H.wv e = .num n := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  swap
  · exact absurd hw (take_mem T).2.1
  rcases F.op with ⟨q, h⟩ | h
  · obtain ⟨n, hn⟩ := B F h
    exact ⟨n, by simp only [Exec.wv, F.ev, Exec.acc?, h]; exact hn⟩
  · exact ⟨0, by simp [Exec.wv, F.ev, Exec.acc?, h]⟩

theorem px (U : UseL W c o e) (hl : W.H.In e (sm k c o)) : Px W c e := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  · exact fill_px F hl
  · exact take_px T hl
theorem mem (U : UseL W c o e) : ∀ l, W.H.In e l → ∃ o', l = sm k c o' := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  · exact (fill_mem F).2.2
  · exact (take_mem T).2.2.2.2

theorem covered (TN : Sums W) (TA : ToldAll W) (U : UseL W c o e) (hl : W.H.In e (sm k c o)) (hr : W.H.Reads e) : ∃ x, UseL W c o x ∧ W.H.Writes x ∧ W.H.In x (sm k c o) ∧ x ≠ e ∧ W.H.Cause x e := by
  obtain ⟨j', hj, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, q1, T⟩⟩ := U
  · exfalso
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Reads, Exec.acc?, F.ev, h, Op.reads] at hr
  · obtain ⟨x, u, iu, i1, b1, F, hin, hb⟩ := take_covered TN TA T hj q1
    have hw := (fill_mem F).1
    have hne : x ≠ e := by rintro rfl; exact (take_mem T).2.1 hw
    exact ⟨x, ⟨j', hj, .inl ⟨u, iu, i1, b1, g, (stage_pair TN T.who.2.2 (take_told T) (fill_told F) _ _).1 q1, F⟩⟩, hw, hin, hne, (fill_px F hin).cause (take_px T hl) hne hb⟩

/-- It reads or writes, not both. -/
theorem alone (U : UseL W c o e) (hr : W.H.Reads e) (hw : W.H.Writes e) : False := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  · rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Reads, Exec.acc?, F.ev, h, Op.reads] at hr
  · exact (take_mem T).2.1 hw
/-- What shares a unit with a writer writes: the matrix unit's units only read here. -/
theorem same (U : UseL W c o e) (V : UseL W c o x) (hw : W.H.Writes e) (h : W.H.SameUnit e x) : W.H.Writes x ∧ W.H.operand? x = none := by
  obtain ⟨_, -, ⟨_, _, i0, _, _, -, F⟩ | ⟨_, _, _, _, _, _, _, -, T⟩⟩ := U
  swap
  · exact absurd hw (take_mem T).2.1
  obtain ⟨i1, h1, h2⟩ := h
  have h1 : i0 = i1 := by simpa [Exec.issueOf, F.ev] using h1
  subst h1
  obtain ⟨_, -, ⟨_, _, _, _, _, -, F'⟩ | ⟨_, _, _, _, i2, _, a, -, T⟩⟩ := V
  · refine ⟨(fill_mem F').1, ?_⟩
    rcases F'.op with ⟨q, h⟩ | h <;> simp [Exec.operand?, Exec.acc?, F'.ev, h, Op.operand?]
  · have h2 : i2 = i0 := by simpa [Exec.issueOf, T.ev] using h2
    subst h2
    have := F.issue.symm.trans T.issue
    rcases T.kind with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases this

/-- **Whoever uses it does so in the block's life.** -/
theorem life (TN : Sums W) (TA : ToldAll W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) (U : UseL W c o e) : W.H.InLifetime (k.κ.val, c) e := by
  obtain ⟨-, -, t, i, i0, y, h2, h3, h4, h5⟩ := U.data
  have hc : c < 148 := by have := W.set.cta t; unfold ld at h5; omega
  obtain ⟨u, u1, u2, -⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, h1⟩ := epi_exit hx ok hd (u := u) (by omega)
  obtain ⟨s, s1, s2, s3⟩ := born h2 h4 hc h5.symm
  exact ⟨⟨s, s1, s2, .inr (s3.tail (.inl (.inr (.inl h3))))⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], .inl (U.over TN TA hz u1 (by omega) h1 (by simp [Exec.tcgen05, hz]))⟩
end UseL

/-- **Every byte of the stages from 114,688 on is safe.** -/
theorem stages_safe (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) {lo hi : Nat} (h1 : 114688 ≤ lo) (h2 : hi ≤ 228352) : SafeSm W lo hi := by
  intro c o h3 h4
  refine Protected.of_shared (T := fun e => UseL W c o e ∧ W.H.In e (sm k c o)) W.ha (fun hi hm hl => ⟨stage_use TN TA hl hi hm (by omega) (by omega) (by omega), hl⟩) (fun _ _ hi hl => init_sm hi hl) (fun U => U.1.data.1) (fun hd {e} U hl => ?_) (fun U hw => U.1.num B hw) (fun U V hl hl' hw hne hsu => uses_ordered TN TA hne hw hl hl' (fun h => by have := hsu h; rw [(U.1.same V.1 hw h).2] at this; cases this) U.1 V.1) fun U hl hr => ?_
  · rw [(home_sm W c o).1]; exact U.1.life TN TA hx ok hd
  · obtain ⟨x, g1, g2, g3, g4, g5⟩ := U.1.covered TN TA hl hr
    exact ⟨x, ⟨g1, g3⟩, g2, g3, g4, g5⟩
theorem safe_tokens (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : SafeSm W 114688 120832 := stages_safe TN TA B hx ok (by decide) (by decide)
theorem safe_weights (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : SafeSm W 120832 219136 := stages_safe TN TA B hx ok (by decide) (by decide)
theorem safe_tokenScales (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : SafeSm W 219136 225280 := stages_safe TN TA B hx ok (by decide) (by decide)
theorem safe_weightScales (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) : SafeSm W 225280 228352 := stages_safe TN TA B hx ok (by decide) (by decide)

theorem not_late {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i < tlen ∧ tab earlyT (W.pc t i) = some 0) : cnt (W.st t) 5803 i = 0 := by
  have := (W.way t).pot early_pot hi.le h.1 h.2
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- It is a use from before the block's last barrier but one. -/
theorem UseL.old {c o : Nat} {e : W.E} (U : UseL W c o e) : Old W e := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, T⟩⟩ := U
  · exact ⟨t, i, ⟨i0, 0, _, F.issue, .inr (by simp [Exec.issueOf, F.ev])⟩, not_late (ev_lt F.issue) ((by decide : ∀ x ∈ putCp, x.1 < tlen ∧ tab earlyT x.1 = some 0) _ F.line)⟩
  · exact ⟨t, i, ⟨i0, 0, _, T.issue, .inr (by simp [Exec.issueOf, T.ev])⟩, not_late (ev_lt T.issue) ((by decide : ∀ x ∈ takeL, x.1 < tlen ∧ tab earlyT x.1 = some 0) _ T.line)⟩

/-- What an old use of a byte of the tokens' stages is. -/
theorem old_use (TN : Sums W) (TA : ToldAll W) {c o : Nat} (h1 : 47104 ≤ o) (h2 : o < 114688) {e : W.E} (h : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm k c o)) : UseL W c o e := by
  refine stage_use TN TA hl ?_ hm h1 (by omega) fun _ => h
  obtain ⟨t, i, ⟨i0, j, y, h3, h4⟩, -⟩ := h
  rcases h4 with rfl | h4
  · exact not_init_own h3
  · obtain ⟨b, hb⟩ := issue_unit h4; exact unit_new hb

/-- **The tokens' stages in the first part of the array, in the first use of these bytes.** -/
theorem safe_old_tokens (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) {c o : Nat} (h1 : 47104 ≤ o) (h2 : o < 114688) : SafeOld W c o where
  data := fun {e} h hm hl => by
    have U := old_use TN TA h1 h2 h hm hl
    exact ⟨U.data.1.1, U.data.1.2.2, fun hw _ => U.num B hw⟩
  order := fun {a b} ha hb hne hw hm hl hl' hsu => .inr ((uses_ordered TN TA hne hw hl hl' hsu (old_use TN TA h1 h2 ha (.inr hw) hl) (old_use TN TA h1 h2 hb hm hl')).imp_right .inl)
  cover := fun {e} h hr hl => by
    obtain ⟨x, V, g1, g2, g3, g4⟩ := (old_use TN TA h1 h2 h (.inl hr) hl).covered TN TA hl hr
    exact ⟨x, V.old, g1, V.data.2.1, g2, g3, g4⟩
  life := fun hd {e} h ⟨hm, hl, _⟩ => (old_use TN TA h1 h2 h hm hl).life TN TA hx ok hd
  over := fun {a e t i j y} h hm hl hc hw hn he ht => by
    refine (old_use TN TA h1 h2 h hm hl).over TN TA he hc hw ?_ ht
    have hi := ev_lt he
    obtain ⟨m, m1, m2, -⟩ := (W.way t).last_visit hn
    obtain ⟨m', m3, m4, -⟩ := (W.way t).since_dom dom5774 (i := m) (by omega) (by rw [show (W.st t m).pc = 5803 from m2]; rfl) (by rw [show (W.st t m).pc = 5803 from m2]; decide)
    have := cntL_mono (L := barLs 9) (st := W.st t) (show m' + 1 ≤ i by omega)
    have hin : (W.st t m').pc ∈ barLs 9 := by rw [m4]; decide
    simp only [cntL, hin, ite_true] at this; omega

/-- **And what the last part asks of them**, which uses these bytes again. -/
theorem stage_first (TN : Sums W) (TA : ToldAll W) (B : MegaMoeEightGpus.FedNums W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (c o : Nat) (h1 : 47104 ≤ o) (h2 : o < 114688) : FirstUse W c o where
  safe := safe_old_tokens TN TA B hx ok h1 h2
  life := fun hd {e} h ⟨hm, hl, _⟩ => (old_use TN TA h1 h2 h hm hl).life TN TA hx ok hd
  address := fun h hm hl => ((old_use TN TA h1 h2 h hm hl).px hl).2.2
  fenced := fun {e f t r j} h hm hl hf hc => by
    have U := old_use TN TA h1 h2 h hm hl
    have hfc : W.H.ctaOf f = (k.κ.val, c) := (cta_own hf).trans (by rw [hc])
    refine .inr (ProxyFence.shared hf (U.px hl).1 ((U.px hl).2.1.trans hfc.symm) fun l h => ?_)
    obtain ⟨o', rfl⟩ := U.mem l h
    exact ⟨(home_sm W c o').2, by rw [hfc]; exact (home_sm W c o').1⟩
  apart := fun {a b} ha hb hw hr hl hl' _ hsu => by
    have V := old_use TN TA h1 h2 hb (.inl hr) hl'
    have := ((old_use TN TA h1 h2 ha (.inr hw) hl).same V hw hsu).1
    exact V.alone hr this
  both := fun h hr hw hl => ((old_use TN TA h1 h2 h (.inl hr) hl).alone hr hw).elim
end World
end Lachesis.MegaMoeEightGpus
