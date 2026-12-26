import Kernels.MegaMoe.LoadE
import Kernels.MegaMoe.LoadN
import Kernels.MegaMoe.Life
import Kernels.MegaMoe.Rooms
import Kernels.MegaMoe.WordM

/-! # The loaders' stages in shared memory are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem exit_ways : ((List.range 16).all fun w => (List.range 2).all fun r => !Nat.ble 8 w || (predR (2 * w + r) 5923).all fun p => within [(5404, 5873)] p) = true := by decide +kernel
theorem dom5403 : domOk 5403 [(5404, 5873)] = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- In a run that ended a thread of the epilogue exits behind its barrier with the matrix work. -/
theorem epi_exit (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) {u : Thread k} (hw : 8 ≤ wp u) : ∃ (z : W.E) (m : Nat), W.H.ev z = .own u (u, m) 0 .exit ∧ 0 < cntL (barLs 9) (W.st u) m := by
  obtain ⟨z, m, hm, hz, -⟩ := W.exits told_all_right hx hd u
  have hp : ∀ i, W.Past u i := fun i j _ => W.done_of hx u j
  obtain ⟨m', n, rc, h1, hr, h2⟩ := own_pos hz
  cases h1
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  have h5 := ((valid_of_ev hz (by simp) hr).rare h3).1 (List.mem_of_getElem? h4)
  unfold Exited at h5
  rw [List.getElem?_eq_none_iff, W.set.length u] at h5
  have hl : W.pc u (W.runs u).length = len := by
    rw [← hm]
    refine ((W.tape u).inv (show m + 1 ≤ _ by omega)).1.resolve_right fun h => ?_
    obtain ⟨⟨f, stop, h, -⟩, -⟩ := h
    obtain ⟨-, -, -, h, -⟩ := scan_cases h; omega
  have h6 := left_by told_all_right (hp _) hl
  obtain ⟨m1, h7, h8, -⟩ := (W.way u).last_visit (K := 5923) (i := (W.runs u).length) (n := cnt (W.st u) 5923 (W.runs u).length - 1) (by omega)
  have h9 : m1 = m := by
    have h10 : line (W.st u m1).pc = (none, .exit) := (congrArg line h8).trans outs.2.2.2.2
    have h11 := ((W.way u).nx h7).ended (.inl h10)
    by_contra hne
    exact absurd ((W.way u).pc_lt (i := m1 + 1) (by omega)) (by omega)
  subst h9
  refine ⟨z, _, hz, ?_⟩
  have h8 : W.pc u m1 = 5923 := h8
  obtain ⟨m, rfl⟩ : ∃ m', m1 = m' + 1 := by
    cases m1 with
    | zero => exact absurd ((W.way u).pc0.symm.trans h8) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have h10 := came_role (t := u) (i := m) (by omega) (hp _) (by rw [h8]; decide)
  rw [h8] at h10
  have h11 := List.all_eq_true.1 (List.all_eq_true.1 exit_ways (wp u) (List.mem_range.2 (W.wp_lt u))) (rk u) (List.mem_range.2 (rk_lt u))
  rw [Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_false_iff_not] at h11
  have h12 := List.all_eq_true.1 (h11.resolve_left fun h => h hw) _ h10
  obtain ⟨j, j1, j2, -⟩ := (W.way u).since_dom dom5403 (i := m) (by omega) h12 ((W.way u).pc_lt (by omega))
  have := cntL_mono (L := barLs 9) (st := W.st u) (show j + 1 ≤ m + 1 by omega)
  have hin : (W.st u j).pc ∈ barLs 9 := by rw [j2]; decide
  simp only [cntL, hin, ite_true] at this ⊢; omega

/-- A use of a byte of the stages. -/
def UseL (W : World k d C) (c o : Nat) (e : W.E) : Prop := ∃ j ∈ [3, 4, 5, 6], (∃ t i i0 b g, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf c g j ∧ Fills W c j g e t i i0 b) ∨
  ∃ t i δ g i0 b a, stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + W.bytesOf t.1 g j ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ Takes W c g e t i δ i0 b a

theorem unit_new {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) : ¬W.H.IsInit e := by rintro ⟨l, v, h'⟩; rw [h] at h'; cases h'

namespace UseL
variable {c o : Nat} {e x : W.E}

/-- **Every use is over for the epilogue** behind its barrier with the matrix work. -/
theorem over (TN : Totals W N) (U : UseL W c o e) {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev x = .own t (t, i) j y) (hc : t.1.val = c) (hw : 8 ≤ wp t) (h : 0 < cntL (barLs 9) (W.st t) i) (tc : W.H.tcgen05 x = false) : W.H.BaseCause e x := by
  obtain ⟨j', -, ⟨_, _, _, _, _, -, -, F⟩ | ⟨_, _, _, _, _, _, _, -, -, -, T⟩⟩ := U
  · exact fill_over TN F he hc hw h tc
  · exact take_over TN T he (by rw [hc]) hw h tc

/-- Whose record it is, and that it is no barrier's; it reads a number that is defined, or writes one. -/
theorem data (U : UseL W c o e) : W.H.Data e ∧ ¬W.H.IsInit e ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ W.H.issueOf e = some i0 ∧ 120 ≤ W.pc t i ∧ ld t.1 = ld c := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, -, -, T⟩⟩ := U
  · refine ⟨?_, unit_new F.ev, t, i, i0, _, F.issue, by simp [Exec.issueOf, F.ev], (by decide : ∀ x ∈ putCp, 120 ≤ x.1) _ F.line, by rw [F.cta]⟩
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, F.ev, h, Op.obj, Op.scope?, Op.defined]
  · refine ⟨?_, unit_new T.ev, t, i, i0, _, T.issue, by simp [Exec.issueOf, T.ev], (by decide : ∀ x ∈ takeL, 120 ≤ x.1) _ T.line, T.who.2.2⟩
    obtain ⟨op, v, h, -⟩ := T.op
    simp [Exec.Data, Exec.obj, Exec.strong, Exec.acc?, Exec.scope?, T.ev, h, Op.obj, Op.scope?, Exec.Reads, Exec.rv, Op.rv?, Op.reads, Op.defined]
    rintro n rfl; rfl

theorem num (TN : Totals W N) (U : UseL W c o e) (hl : W.H.In e (sm c o)) (h1 : 1024 ≤ o) (h2 : o < 205632) (hw : W.H.Writes e) : ∃ n, W.H.wv e = .num n :=
  bytes_num TN e U.data.2.1 hw ⟨_, hl, .inr ⟨c, o, h1, h2, rfl⟩⟩

theorem covered (TN : Totals W N) (U : UseL W c o e) (hl : W.H.In e (sm c o)) (hr : W.H.Reads e) : ∃ x, UseL W c o x ∧ W.H.Writes x ∧ W.H.In x (sm c o) ∧ x ≠ e ∧ W.H.Cause x e := by
  obtain ⟨j', hj, ⟨t, i, i0, b, g, -, -, F⟩ | ⟨t, i, δ, g, i0, b, a, q1, q2, hP, T⟩⟩ := U
  · exfalso
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Reads, Exec.acc?, F.ev, h, Op.reads] at hr
  · have hj' : 3 ≤ j' ∧ j' ≤ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    obtain ⟨x, u, iu, i1, b1, F, hin, hb⟩ := take_covered TN T hj' q1 q2 hP
    have hw := (fill_mem F).1
    have hne : x ≠ e := by rintro rfl; exact (take_mem T).2.1 hw
    have p1 := fill_px F hin
    have p2 := take_px T hl
    refine ⟨x, ⟨j', hj, .inl ⟨u, iu, i1, b1, g, q1, ?_, F⟩⟩, hw, hin, hne, .inl (hb.one_proxy hne (p1.1.trans p2.1.symm) (.inr (p1.2.trans p2.2.symm)))⟩
    rw [← bytes_pair TN F hP T.who.2.2]; exact q2

/-- **Whoever uses it does so in the block's life.** -/
theorem life (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) (U : UseL W c o e) (hc : c < 148) : W.H.InLifetime c e := by
  obtain ⟨u, u1, u2, -⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, hz, h1⟩ := epi_exit hx hd (u := u) (by omega)
  obtain ⟨-, -, t, i, i0, y, h2, h3, h4, h5⟩ := U.data
  obtain ⟨s, s1, s2, s3⟩ := born h2 h4 hc h5.symm
  exact ⟨⟨s, s1, s2, .inr (s3.tail (.inl (.inr (.inl h3))))⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], .inl (U.over (told_all_right W) hz u1 (by omega) h1 (by simp [Exec.tcgen05, hz]))⟩
end UseL

/-- **Every byte of the stages from 65,536 on is safe.** -/
theorem stages_safe (hx : (k.prog d).Executes W.runs W.H) {lo hi : Nat} (h1 : 65536 ≤ lo) (h2 : hi ≤ 204288) : SafeSm W lo hi := by
  have TN := told_all_right W
  intro c o h3 h4
  refine Protected.of_shared (T := fun e => UseL W c o e ∧ W.H.In e (sm c o)) W.ha (fun hi hm hl => ⟨stage_use TN hl hi hm (by omega) (by omega) (by omega), hl⟩) ?_ (fun U => U.1.data.1) (fun hd {e} U hl => ?_) (fun U hw => U.1.num TN U.2 (by omega) (by omega) hw) (fun U V hl hl' hw hne hsu => uses_ordered TN hne hw hl hl' hsu U.1 V.1) fun U hl hr => ?_
  · rintro w e - - ⟨l, v, hw⟩ hl
    obtain rfl : l = sm c o := by simpa [Exec.In, Exec.fp, hw, eq_comm] using hl
    simp [Exec.wv, hw, W.he.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?, sm_def, Val.obj]
  · rw [(home_sm W c o).1]
    refine U.1.life hx hd ?_
    obtain ⟨-, -, t, i, i0, y, -, -, -, h5⟩ := U.1.data
    have := W.set.cta t; unfold ld at h5; omega
  · obtain ⟨x, g1, g2, g3, g4, g5⟩ := U.1.covered TN hl hr
    exact ⟨x, ⟨g1, g3⟩, g2, g3, g4, g5⟩

theorem safe_tokens (hx : (k.prog d).Executes W.runs W.H) : SafeSm W 65536 114688 := stages_safe hx (by decide) (by decide)
theorem safe_weights (hx : (k.prog d).Executes W.runs W.H) : SafeSm W 114688 196608 := stages_safe hx (by decide) (by decide)
theorem safe_tokenScales (hx : (k.prog d).Executes W.runs W.H) : SafeSm W 196608 201728 := stages_safe hx (by decide) (by decide)
theorem safe_weightScales (hx : (k.prog d).Executes W.runs W.H) : SafeSm W 201728 204288 := stages_safe hx (by decide) (by decide)

theorem early_pot : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1186, 0), (1367, 2580, 0)]) [(5430, 1)] q = true := tab_ok (by decide +kernel)
theorem not_late {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 1504 ≤ W.pc t i ∧ W.pc t i < 2331) : cnt (W.st t) 5430 i = 0 := by
  have ht : ∀ p < 2331, 1504 ≤ p → tab [(0, 248, 0), (1170, 1186, 0), (1367, 2580, 0)] p = some (0 : Int) := fun p h1 h2 => by
    have a1 : (Nat.ble 0 p && Nat.blt p 248) = false := by rw [Bool.and_eq_false_iff]; right; rw [blt_dec]; exact decide_eq_false (by omega)
    have a2 : (Nat.ble 1170 p && Nat.blt p 1186) = false := by rw [Bool.and_eq_false_iff]; right; rw [blt_dec]; exact decide_eq_false (by omega)
    have a3 : (Nat.ble 1367 p && Nat.blt p 2580) = true := by rw [Bool.and_eq_true, ble_dec, blt_dec]; exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    simp only [tab, List.find?, a1, a2, a3]; rfl
  have := (W.way t).pot early_pot hi.le ((W.way t).pc_lt hi) (ht _ h.2 h.1)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- It is a use from before the block's last barrier but one. -/
theorem UseL.old {c o : Nat} {e : W.E} (U : UseL W c o e) : Old W e := by
  obtain ⟨j', -, ⟨t, i, i0, b, g, -, -, F⟩ | ⟨t, i, δ, g, i0, b, a, -, -, -, T⟩⟩ := U
  · exact ⟨t, i, ⟨i0, 0, _, F.issue, .inr (by simp [Exec.issueOf, F.ev])⟩, not_late (ev_lt F.issue) ((by decide : ∀ x ∈ putCp, 1504 ≤ x.1 ∧ x.1 < 2331) _ F.line)⟩
  · exact ⟨t, i, ⟨i0, 0, _, T.issue, .inr (by simp [Exec.issueOf, T.ev])⟩, not_late (ev_lt T.issue) ((by decide : ∀ x ∈ takeL, 1504 ≤ x.1 ∧ x.1 < 2331) _ T.line)⟩

/-- **The tokens' stages in the first part of the array, in the first use of these bytes.** -/
theorem safe_old_tokens (hx : (k.prog d).Executes W.runs W.H) {c o : Nat} (h1 : 37888 ≤ o) (h2 : o < 65536) : SafeOld W c o := by
  have TN := told_all_right W
  have get : ∀ {e : W.E}, Old W e → W.H.IsMemOp e → W.H.In e (sm c o) → UseL W c o e := fun {e} h hm hl => by
    refine stage_use TN hl ?_ hm h1 (by omega) fun _ => h
    obtain ⟨t, i, ⟨i0, j, y, h3, h4⟩, -⟩ := h
    rcases h4 with rfl | h4
    · exact not_init_own h3
    · obtain ⟨b, hb⟩ := issue_unit h4; exact unit_new hb
  refine ⟨fun {e} h hm hl => ?_, fun {a b} ha hb hne hw hm hl hl' hsu => ?_, fun {e} h hr hl => ?_, fun hd {e} h hrem => ?_, fun {a e t i j y} h hm hl hc hw hn he ht => ?_⟩
  · have U := get h hm hl
    exact ⟨U.data.1.1, U.data.1.2.2, fun hw _ => U.num TN hl (by omega) (by omega) hw⟩
  · exact .inr ((uses_ordered TN hne hw hl hl' hsu (get ha (.inr hw) hl) (get hb hm hl')).imp_right .inl)
  · obtain ⟨x, V, g1, g2, g3, g4⟩ := (get h (.inl hr) hl).covered TN hl hr
    exact ⟨x, V.old, g1, V.data.2.1, g2, g3, g4⟩
  · obtain ⟨hm, hl, -, -⟩ := hrem
    have U := get h hm hl
    refine U.life hx hd ?_
    obtain ⟨-, -, t, i, i0, y, -, -, -, h5⟩ := U.data
    have := W.set.cta t; unfold ld at h5; omega
  · refine (get h hm hl).over TN he hc hw ?_ ht
    have hi := ev_lt he
    obtain ⟨m, m1, m2, -⟩ := (W.way t).last_visit hn
    obtain ⟨m', m3, m4, -⟩ := (W.way t).since_dom dom5403 (i := m) (by omega) (by rw [show (W.st t m).pc = 5430 from m2]; rfl) (by rw [show (W.st t m).pc = 5430 from m2]; decide)
    have := cntL_mono (L := barLs 9) (st := W.st t) (show m' + 1 ≤ i by omega)
    have hin : (W.st t m').pc ∈ barLs 9 := by rw [m4]; decide
    simp only [cntL, hin, ite_true] at this; omega

/-- **What the matrix unit takes from is the step's fill.** -/
theorem taken_from (TN : Totals W N) {c o : Nat} {e w : W.E} (h1 : 65536 ≤ o) (h2 : o < 204288) (hrf : W.H.rf w (sm c o) e) (hi : ¬W.H.IsInit e) :
    ∃ (j g : Nat) (t : Thread k) (i δ : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (a : AsyncOp), (3 ≤ j ∧ j ≤ 6) ∧ stOff j (g % 5) ≤ o ∧ o < stOff j (g % 5) + stLen j ∧ Takes W c g e t i δ i0 b a ∧ ∃ t' i' i0' b', Fills W c j g w t' i' i0' b' := by
  obtain ⟨hw, hr, hlw, hle⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨j, hj, ⟨_, _, _, _, _, -, -, F⟩ | ⟨t, i, δ, g, i0, b, a, q1, q2, hP, T⟩⟩ := stage_use TN hle hi (.inl hr) (by omega) h2 (by omega)
  · exfalso
    rcases F.op with ⟨q, h⟩ | h <;> simp [Exec.Reads, Exec.acc?, F.ev, h, Op.reads] at hr
  have rng : ∀ {j}, j ∈ [3, 4, 5, 6] → 3 ≤ j ∧ j ≤ 6 := fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  have hb := (W.bytes_upd (c := t.1) (g := g) (rng hj)).2.2.1
  refine ⟨j, g, t, i, δ, i0, b, a, rng hj, q1, by omega, T, ?_⟩
  obtain ⟨x, u, iu, i1, b1, F, hin, hbc⟩ := take_covered TN T (rng hj) q1 q2 hP
  have hxw := (fill_mem F).1
  have p1 := fill_px F hin
  have p2 := take_px T hle
  have hne : x ≠ e := by rintro rfl; exact (take_mem T).2.1 hxw
  have hc : W.H.Cause x e := .inl (hbc.one_proxy hne (p1.1.trans p2.1.symm) (.inr (p1.2.trans p2.2.symm)))
  by_cases hwx : w = x
  · subst hwx; exact ⟨u, iu, i1, b1, F⟩
  have over : ¬W.H.co w x := fun hco => W.ha.no_read_overwritten hrf hxw hin (fun e => hwx e.symm) hne hc hco
  by_cases hin0 : W.H.IsInit w
  · exact absurd (W.ha.wf.co_init _ _ hin0 hxw ⟨_, hlw, hin⟩ hwx) over
  obtain ⟨j', hj', ⟨t', i', i0', b', g', r1, r2, F'⟩ | ⟨_, _, _, _, _, _, _, -, -, -, T'⟩⟩ := stage_use TN hlw hin0 (.inr hw) (by omega) h2 (by omega)
  swap
  · exact absurd hw (take_mem T').2.1
  obtain ⟨rfl, hs⟩ := one_stage (rng hj') (rng hj) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (W.bytes_upd (rng hj')).2.2.1 hb r1 r2 q1 q2
  have p3 := fill_px F' hlw
  rcases Nat.lt_trichotomy g' g with h | rfl | h
  · exfalso
    have h3 : W.H.Cause w x := .inl ((fill_fill TN F' F h hs).one_proxy hwx (p3.1.trans p1.1.symm) (.inr (p3.2.trans p1.2.symm)))
    rcases W.ha.wf.co_total _ _ hw hxw ⟨_, hlw, hin⟩ hwx with h5 | h5
    · exact over h5
    · exact W.ha.cohCause _ _ (.inr (.inl h5)) h3
  · exact ⟨t', i', i0', b', F'⟩
  · exfalso
    have hne' : e ≠ w := by rintro rfl; exact (take_mem T).2.1 hw
    exact W.ha.not_cause_rf hrf (.inl ((take_fill TN T F' h hs.symm).one_proxy hne' (p2.1.trans p3.1.symm) (.inr (p2.2.trans p3.2.symm))))

/-- **What two readings of a stage of the tokens' scales in one step find** comes from one write. -/
theorem scale_one {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i i' : Nat} {e e' i0 i0' w w' : W.E} {b b' : Access Loc W.E .unit} {c o : Nat}
    (h : W.H.ev e = .unit i0 b) (hi : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)))
    (h' : W.H.ev e' = .unit i0' b') (hi' : W.H.ev i0' = .own t (t, i') 0 (.issue (.tcCp true)))
    (hg : stp W t i = stp W t i') (h1 : 196608 ≤ o) (h2 : o < 201728)
    (hr : W.H.rf w (sm c o) e) (hr' : W.H.rf w' (sm c o) e') : w = w' := by
  obtain ⟨-, -, hl, -⟩ := W.ha.wf.rf_wf _ _ _ hr
  obtain ⟨-, -, hl', -⟩ := W.ha.wf.rf_wf _ _ _ hr'
  obtain ⟨j, g, u, iu, δ, i1, b1, a1, hj, r1, r2, T, _, _, _, _, F⟩ := taken_from TN (by omega) (by omega) hr (unit_new h)
  obtain ⟨j', g', u', iu', δ', i1', b1', a1', hj', r1', r2', T', _, _, _, _, F'⟩ := taken_from TN (by omega) (by omega) hr' (unit_new h')
  obtain ⟨rfl, hs⟩ := one_stage hj hj' (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) le_rfl le_rfl r1 r2 r1' r2'
  have same : ∀ {e i0 i1 : W.E} {b b1 : Access Loc W.E .unit} {u : Thread k} {i iu : Nat} {a : AsyncOp}, W.H.ev e = .unit i0 b → W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)) → W.H.ev e = .unit i1 b1 → W.H.ev i1 = .own u (u, iu) 0 (.issue a) → u = t ∧ iu = i := fun {e i0 i1 b b1 u i iu a} g1 g2 g3 g4 => by
    have : i0 = i1 := by
      have a1 : W.H.issueOf e = some i0 := by simp [Exec.issueOf, g1]
      have a2 : W.H.issueOf e = some i1 := by simp [Exec.issueOf, g3]
      exact Option.some.inj (a1.symm.trans a2)
    subst this
    have := g4.symm.trans g2; cases this; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := same h hi T.ev T.issue
  obtain ⟨rfl, rfl⟩ := same h' hi' T'.ev T'.issue
  obtain rfl : g = g' := by have := T.step; have := T'.step; omega
  exact fill_one TN F F' hl hl' (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.stages_safe
#print axioms Lachesis.MegaMoe.World.safe_old_tokens
#print axioms Lachesis.MegaMoe.World.scale_one
