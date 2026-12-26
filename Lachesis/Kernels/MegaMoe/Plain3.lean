import Kernels.MegaMoe.Plain2
import Kernels.MegaMoe.PlainT
import Kernels.MegaMoe.Main
import Proofs.Kit.RegisterRound
import Proofs.Kit.Warp.Protect

/-! # The words by which threads meet are used well

A warp's meetings, a block's named barriers, a pair's rounds, and the rounds in which the four warps of a group give up registers or ask for them (`setmaxnreg`): of these a thread has one, at the line of its warps, and in a run that ends all have come to it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem Counted.safe {l : Loc} (hC : W.H.Counted l) (hs : W.H.space l = .res) : Safe W l :=
  .resource hs hC.reads hC.atomic (fun _ hl _ h => hC.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hC.owed W.he W.ha hw hl)

/-- **The words of a warp's meetings.** -/
theorem safe_meet (W : World k d C) (c w μ n : Nat) : Safe W (.meet c w μ n) := Counted.safe (Warp.meet_counted W.set.apart W.later W.he c w μ n) (by rw [W.he.space]; rfl)
/-- **The rounds of a pair.** -/
theorem safe_round (W : World k d C) (c m : Nat) : Safe W (.cround c m) := Counted.safe (W.round_counted c m) (by rw [W.he.space]; rfl)

/-- **The words of a block's named barriers.** -/
theorem safe_bar (W : World k d C) (c : Nat) (b : BarId) : Safe W (.bar c b) := by
  have R := bar_rules W
  have mode {a : W.E} (hi : ¬W.H.IsInit a) (hl : W.H.In a (.bar c b)) : W.H.Reads a ∧ W.H.obj a = true ∧ W.H.fp a = [.bar c b] := by
    rcases bar_event hl hi with ⟨_, _, _, _, _, -, -, -, -, -, -, -, D⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩ <;>
      exact ⟨by simp [Exec.Reads, acc?, D, Op.reads], by simp [Exec.obj, acc?, D, Op.obj, Upd.obj, Cond.obj], by simp [Exec.fp, D, Ev.fp]⟩
  have st {a : W.E} (hi : ¬W.H.IsInit a) (hl : W.H.In a (.bar c b)) : ∃ m S, W.H.rv a = (Mode.bar (barN b) (barN b)).state m S := by
    obtain ⟨z0, hz⟩ := bar_word hl hi
    obtain ⟨h1, h2, h3⟩ := mode hi hl
    have hr : Plan.Reading W.H z0 a := ⟨h1, hi, .inl h2, (bar_event hl hi).elim (fun h => hz.arr a h) fun h => hz.wait a h⟩
    obtain ⟨s, hs⟩ := hz.source R W.ha hr (R.earlier W.ha _)
    have ih : (barP W).EarlierGood W.H a := fun _ _ => R.good W.ha _
    obtain ⟨m, S, hh⟩ := ih.history R W.ha hz hr hs
    exact ⟨m, S, hh.read W.ha hz hr hs⟩
  refine .resource (by rw [W.he.space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩) (fun {a} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · rcases bar_event hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩
    · exact ((R.good W.ha a).arr h).defined op hop
    · obtain ⟨m, S, hs⟩ := st hi hl
      simp [Exec.rv, acc?, D, Op.mapR, Op.rv?] at hs
      subst hs
      simp [acc?, D, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state]
  · rcases bar_event hl hi with ⟨m, p, h⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, D⟩
    · obtain ⟨m', S, hh⟩ := ((R.good W.ha a).arr h).history
      rw [hh.value]; rfl
    · simp [Exec.Writes, acc?, D, Op.writes] at hw

/-! ## Registers given up and asked for -/

theorem mask_all (W : World k d C) (t : Thread k) : (env k d t).wgLanes = 2 ^ 128 - 1 := by
  change (((List.range 128).filter fun j => t.2.val / 128 * 128 + j < k.nthreads).map (2 ^ ·)).sum = _
  have := W.set.tid t
  rw [List.filter_eq_self.2 fun j hj => by rw [List.mem_range] at hj; rw [decide_eq_true_eq]; have := W.set.nthreads; omega]
  decide

/-- What a line at a word of its own touches. -/
theorem words_rec {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hw : Lie.words i = true) :
    r.unit = [] ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp = [(env k d t).meet full s.meets] ∨ (∃ c id, b.fp = [.bar c id]) ∨ (∃ L n, b.fp = [.cround L n]) ∨ i = .setmaxnreg ∧ ∃ v, b = ⟨[.wg t.1 (t.2 / 128)], .rmw .weak (.wg s.pc (t.2 % 128) (env k d t).wgLanes) none v⟩ := by
  have h0 := List.all_eq_true.1 max_lines s.pc (List.mem_range.2 N.lt)
  have hgd := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
  rw [hl] at h0 hgd
  have mt : ∀ {x ord told pick rest so ok}, meetStep (env k d t) s i x ord told pick rest so ok = some (r, s') → r.unit = [] ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp = [(env k d t).meet full s.meets] ∨ ∃ st ∈ rest, Ev.acc b ∈ st := fun h1 => by
    refine ⟨meet_unit h1, fun st hst b hb => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
    rcases meet_stages h1 (j := j) (n := n) (b := b) (by rw [hj]; exact hn) with h | ⟨-, h⟩
    · exact .inl (by rw [h, N.mask_at hl])
    · obtain ⟨st', h2, h3⟩ := Option.bind_eq_some_iff.1 h
      exact .inr ⟨st', List.mem_of_getElem? h2, List.mem_of_getElem? h3⟩
  cases i with
  | bar a n f =>
    obtain rfl : g = none := by cases g <;> first | rfl | cases hgd
    obtain rfl : f = .sync := of_decide_eq_true h0
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h1
    obtain ⟨id, -, _, -, _, -, h1⟩ := h1
    refine ⟨(mt h1).1, fun st hst b hb => ((mt h1).2 st hst b hb).imp_right ?_⟩
    rintro ⟨st, h2, h3⟩
    refine .inl ⟨t.1, id, ?_⟩
    simp only [barEvs] at h2
    rcases List.mem_append.1 h2 with h2 | h2
    · rw [List.mem_singleton] at h2; subst h2; rw [List.mem_singleton, Ev.acc.injEq] at h3; subst h3; rfl
    · split at h2
      · rw [List.mem_singleton] at h2; subst h2; rw [List.mem_singleton, Ev.acc.injEq] at h3; subst h3; rfl
      · cases h2
  | cluArrive | cluWait =>
    obtain rfl : g = none := by cases g <;> first | rfl | cases hgd
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨_, -, h1⟩ := h1
    refine ⟨(mt h1).1, fun st hst b hb => ((mt h1).2 st hst b hb).imp_right ?_⟩
    rintro ⟨st, h2, h3⟩
    rw [List.mem_singleton] at h2; subst h2; rw [List.mem_singleton, Ev.acc.injEq] at h3; subst h3
    exact .inr (.inl ⟨_, _, rfl⟩)
  | setmaxnreg =>
    obtain rfl : g = none := by cases g <;> first | rfl | cases hgd
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨l, hl', h1⟩ := h1
    obtain rfl : Loc.wg t.1 (t.2 / 128) = l := Option.some.inj hl'
    refine ⟨(mt h1).1, fun st hst b hb => ((mt h1).2 st hst b hb).imp_right ?_⟩
    rintro ⟨st, h2, h3⟩
    rw [List.mem_singleton] at h2; subst h2; rw [List.mem_singleton, Ev.acc.injEq] at h3; subst h3
    exact .inr (.inr ⟨rfl, _, rfl⟩)
  | relinquish | casSpin => cases h0
  | _ => cases hw

/-- A thread's own round: its record's third stage. -/
theorem max_rec {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} (hl : line s.pc = (g, .setmaxnreg)) {j n : Nat} {b : Access Loc Empty .thread} (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) {c q : Nat} (hm : Loc.wg c q ∈ b.fp) :
    c = t.1 ∧ q = t.2 / 128 ∧ j = 2 ∧ r.own[2]? = some [.acc b] ∧ ∃ v, b = ⟨[.wg t.1 (t.2 / 128)], .rmw .weak (.wg s.pc (t.2 % 128) (env k d t).wgLanes) none v⟩ := by
  have hgd := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
  rw [hl] at hgd
  obtain rfl : g = none := by cases g <;> first | rfl | cases hgd
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨l, hl', h1⟩ := h1
  obtain rfl : Loc.wg t.1 (t.2 / 128) = l := Option.some.inj hl'
  rcases meet_stages h1 hb with h | ⟨h2, h⟩
  · rw [h, List.mem_singleton] at hm; cases hm
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left] at h
  have hj : j' = 0 ∧ n = 0 := by
    rcases j' with _ | j' <;> rcases n with _ | n <;> simp at h ⊢
  obtain ⟨rfl, rfl⟩ := hj
  simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at h
  subst h
  rw [List.mem_singleton] at hm; cases hm
  refine ⟨rfl, rfl, rfl, ?_, _, rfl⟩
  rcases meet_two (by fullmask) h1 with ⟨l2, h3⟩ | h3
  · rw [h3]; rfl
  · rw [h3] at hb; simp at hb

/-- No variable of the text is a thread's own or the device's. -/
theorem _root_.Lachesis.MegaMoe.Setup.loc_wg (h : Setup k d C) {t : Thread k} {w : Win} (hw : Lie.winG true w = true) {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) :
    (∃ c < 148, ∃ o < smBytes, l = sm c o) ∨ (∃ c < 148, ∃ x < 128, ∃ y < 512, l = .cell c x y) ∨ ∃ a x, l = .heap a x := by
  rcases w with _ | sp | _
  · cases hw
  · cases sp with
    | shared => obtain ⟨o, h1, -, h2⟩ := h.own_inv t hl; exact .inl ⟨_, h.cta t, o, h1, h2⟩
    | global =>
      rw [h.global] at hl
      obtain ⟨_, _, _, _, _, e⟩ := allocLoc_byte hl
      exact .inr (.inr ⟨_, _, e⟩)
    | tmem =>
      change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = _ at hl
      simp only [Vars.locateIn] at hl
      split at hl
      · rename_i h1; cases hl; exact .inr (.inl ⟨_, h.cta t, _, h1.1, _, h1.2, rfl⟩)
      · cases hl
    | _ => cases hw
  · obtain ⟨c, o, -, h1, h2, -, h3⟩ := h.both_inv t hl; exact .inl ⟨c, h1, o, h2, h3⟩

/-- A place that a line names, but for the parameters: a byte of a block's shared array, a cell of Tensor Memory or one of its two keepers, a byte of the device's. -/
def Good (l : Loc) : Prop := (∃ c < 148, ∃ o < smBytes, l = sm c o) ∨ (∃ c < 148, ∃ x < 128, ∃ y < 512, l = .cell c x y) ∨ (∃ c < 148, c % 2 = 0 ∧ (l = .alloc c 2 ∨ l = .hand c)) ∨ ∃ a x, l = .heap a x
theorem shut_good (h : Setup k d C) (t : Thread k) : Lie.Shut true k d t Good where
  loc := fun hw hl => (h.loc_wg hw hl).imp id (Or.imp id .inr)
  alloc := .inr (.inr (.inl ⟨_, by have := h.cta t; unfold ld; omega, by unfold ld; omega, .inl rfl⟩))
  hand := .inr (.inr (.inl ⟨_, by have := h.cta t; unfold ld; omega, by unfold ld; omega, .inr rfl⟩))
  peer := fun {l l'} hl hg => by
    have hc := h.cta t
    have key : ∀ {c c' : Nat}, c < 148 → peerCta k.clusters c = some c' → c' < 148 := fun h1 h2 => by
      rw [h.peer h1] at h2; cases h2; unfold ld; omega
    cases l <;> simp only [pairOf, Option.map_eq_some_iff, reduceCtorEq] at hl
    · obtain ⟨c', h1, rfl⟩ := hl
      rcases hg with ⟨_, _, _, _, e⟩ | ⟨_, h2, x, hx, y, hy, e⟩ | ⟨_, h2, _, e | e⟩ | ⟨_, _, e⟩ <;> first | (rw [sm_def] at e; cases e; done) | cases e
      exact .inr (.inl ⟨_, key h2 h1, _, hx, _, hy, rfl⟩)
theorem Good.no_wg {l : Loc} (h : Good l) (c g : Nat) : l ≠ .wg c g := by
  rintro rfl
  rcases h with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, e | e⟩ | ⟨_, _, e⟩ <;> first | (rw [sm_def] at e; cases e; done) | cases e
theorem Good.no_par {l : Loc} (h : Good l) : ¬Par l := by
  rintro ⟨n, j, rfl⟩
  rcases h with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, e | e⟩ | ⟨_, _, e⟩ <;> first | (rw [sm_def] at e; cases e; done) | cases e

/-- The text's windows: a load of a parameter, or a line that `Lie` speaks of. -/
theorem kinds_all : ((List.range len).all fun p => match line p with | (none, .ld .weak (.sp .param) ..) => true | (_, i) => Lie.words i || Lie.wins true i) = true := by decide +kernel
/-- **What a line touches**: its warp's meeting; a word of the line's own; a parameter, which it only reads; or a good place. -/
theorem touch (h : Setup k d C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') :
    (r.unit = [] ∧ ((∃ n ds a, line s.pc = (none, .ld .weak (.sp .param) n ds a)) ∨ Lie.words (line s.pc).2 = true)) ∨ ∃ μ, Lies (env k d t) s μ Good r := by
  have hk := List.all_eq_true.1 kinds_all s.pc (List.mem_range.2 N.lt)
  split at hk
  · rename_i hl
    obtain ⟨_, _, _, _, -, -, h1, -⟩ := N.rec_ld hl hv
    exact .inl ⟨by rw [h1], .inl ⟨_, _, _, hl⟩⟩
  · rename_i g i _ hl
    cases hw : Lie.words i with
    | true => exact .inl ⟨(words_rec N hv hl hw).1, .inr (by rw [hl]; exact hw)⟩
    | false =>
      rw [hw, Bool.false_or] at hk
      exact .inr ⟨_, Lie.lies (shut_good h t) h (fun g' i' e => by rw [hl] at e; cases e; exact ⟨hw, hk⟩) hv⟩

namespace World
/-- An event at a place that no good one is: its thread's own, at a line at a word of its own, or a load of a parameter. -/
theorem at_word {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hg : ¬Good l) (hm : ∀ c w μ n, l ≠ .meet c w μ n) : ∃ (t : Thread k) (i j n : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (rc.own[j]?).bind (·[n]?) = some (.acc b) ∧ l ∈ b.fp ∧
    ((∃ n ds a, line (W.pc t i) = (none, .ld .weak (.sp .param) n ds a)) ∨ Lie.words (line (W.pc t i)).2 = true) := by
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    simp only [Exec.In, Exec.fp, hev] at hl
    have hxf : x ≠ .fail := by rintro rfl; cases hl
    have hv := valid_of_ev hev hxf hr
    cases x with
    | acc b =>
      refine ⟨t, i, j, n, b, rc, rfl, hr, hv, past_of hev, hx, hl, ?_⟩
      rcases touch W.set (W.nx hr) hv with h | ⟨_, h⟩
      · exact h.2
      · exfalso
        obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
        rcases h.2 st (List.mem_of_getElem? h1) b (List.mem_of_getElem? h2) with h3 | h3
        · change l ∈ b.fp at hl; rw [h3, List.mem_singleton] at hl; exact hm _ _ _ _ hl
        · exact hg (h3 l hl)
    | meet l' o y =>
      exfalso
      obtain ⟨-, rfl, -⟩ := meets_at hr ⟨j, n, hx⟩
      exact hm _ _ _ _ (List.mem_singleton.1 hl)
    | _ => cases hl
  | unit i0 b =>
    exfalso
    obtain ⟨t, n, u, j, rc, b0, x, hr, h1, h2, h3, h4, -⟩ := unit_pos hev
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
    have N := W.nx hr
    have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h8; simp at h8
    simp only [Exec.In, Exec.fp, hev] at hl
    rcases touch W.set N hv with h | ⟨_, h⟩
    · rw [h.1] at h8; simp at h8
    · exact hg (h.1 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) l (by rw [← h4]; exact hl))

theorem wg_event {e : W.E} {c g : Nat} (hl : W.H.In e (.wg c g)) (hi : ¬W.H.IsInit e) : ∃ (t : Thread k) (i : Nat) (v : Val) (rc : Rec), t.1.val = c ∧ t.2.val / 128 = g ∧ (W.runs t)[i]? = some rc ∧ W.Past t i ∧ W.pc t i = maxL g ∧ (∃ y, rc.own[2]? = some [y]) ∧ W.H.ev e = .own t (t, i) 2 (.acc ⟨[.wg c g], .rmw .weak (.wg (maxL g) (t.2 % 128) (2 ^ 128 - 1)) none v⟩) := by
  obtain ⟨t, i, j, n, b, rc, hev, hr, hv, hp, hx, hb, h⟩ := at_word hl hi (fun h => h.no_wg _ _ rfl) (by intro _ _ _ _ h; cases h)
  have N := W.nx hr
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  rcases h with ⟨_, _, _, hln⟩ | hw
  · exfalso
    obtain ⟨_, _, _, _, -, h1, h2, -⟩ := N.rec_ld hln hv
    rw [h2] at hx
    obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hx
    have h3 := List.mem_of_getElem? h3
    rw [List.mem_singleton] at h3; subst h3
    obtain ⟨⟨fp, _⟩, h5, h6⟩ := List.mem_map.1 (List.mem_of_getElem? h4)
    cases h6
    obtain ⟨_, -, h7⟩ := mem_elems h1 (List.fst_mem_of_mem_zipIdx h5) hb
    obtain ⟨_, -, -, h7⟩ := KLaunch.param_locate k W.set.dec.nonshared h7
    cases h7
  obtain ⟨g0, i0, hln⟩ : ∃ g0 i0, line (W.st t i).pc = (g0, i0) := ⟨(line _).1, (line _).2, rfl⟩
  have hw' : Lie.words i0 = true := by rw [← hw]; exact congrArg (fun x => Lie.words x.2) hln.symm
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  have hf := (words_rec N hv hln hw').2 st (List.mem_of_getElem? h1) b (List.mem_of_getElem? h2)
  obtain rfl : i0 = .setmaxnreg := by
    rcases hf with hf | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨hf, -⟩
    · rw [hf, List.mem_singleton] at hb; cases hb
    · rw [hf, List.mem_singleton] at hb; cases hb
    · rw [hf, List.mem_singleton] at hb; cases hb
    · exact hf
  obtain ⟨rfl, rfl, rfl, h3, v, rfl⟩ := max_rec N hv hln hx hb
  have h0 := List.all_eq_true.1 max_lines (W.st t i).pc (List.mem_range.2 N.lt)
  rw [hln] at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨-, h4⟩, h5⟩ := h0
  have h24 : 24 ≤ W.pc t i := by
    obtain ⟨p, h6, h7⟩ := List.any_eq_true.1 h4
    rw [Nat.beq_eq] at h7; change 24 ≤ (W.st t i).pc; rw [h7]; exact (by decide : ∀ p ∈ maxLs, 24 ≤ p) p h6
  have hrl := role hil hp h24
  have hwp : wp t = t.2.val / 32 := rfl
  have hw16 := W.wp_lt t; have hr2 := rk_lt t
  have h6 := List.all_eq_true.1 h5 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [show (roleAt (W.st t i).pc).testBit (2 * wp t + rk t) = true from hrl, Bool.not_true, Bool.false_or, Nat.beq_eq, show (2 * wp t + rk t) / 8 = t.2.val / 128 by omega] at h6
  rw [mask_all W, ← h6] at hev
  exact ⟨t, i, v, rc, rfl, rfl, hr, hp, h6.symm, ⟨_, h3⟩, hev⟩

/-- A thread behind its line stays there. -/
theorem shut_in {t : Thread k} {S : List (Nat × Nat)} (h : shutS S = true) {i j : Nat} (hij : i ≤ j) (hj : j < (W.runs t).length) (hs : within S (W.pc t i) = true) : within S (W.pc t j) = true := by
  induction j, hij using Nat.le_induction with
  | base => exact hs
  | succ j hij ih =>
    have h1 := ih (by omega)
    obtain ⟨⟨a, b⟩, h2, h3⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 h _ h2) (W.pc t j - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc t j - a) = W.pc t j by omega] at h4
    have hl := (W.way t).pc_lt hj
    rcases (W.way t).goes (i := j) (by omega) with h5 | ⟨h5, -⟩
    · omega
    · have := List.all_eq_true.1 h4 _ h5
      rw [Bool.or_eq_true, Nat.beq_eq] at this
      exact this.resolve_right (by change (W.st t (j + 1)).pc < len at hl; omega)
theorem max_once {t : Thread k} {g i j : Nat} (hg : g < 4) (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = maxL g) (h2 : W.pc t j = maxL g) : i = j := by
  have key : ∀ {i j : Nat}, i < j → j < (W.runs t).length → W.pc t i = maxL g → W.pc t j = maxL g → False := fun {i j} hij hj h1 h2 => by
    obtain ⟨a1, a2, a3, -⟩ := maxS_at g hg
    have N := W.nx (List.getElem?_eq_getElem (show i < (W.runs t).length by omega))
    have hl : line (W.st t i).pc = ((line (maxL g)).1, .setmaxnreg) := by
      rw [show (W.st t i).pc = maxL g from h1]
      have : ∀ p ∈ maxLs, (line p).2 = .setmaxnreg := by decide +kernel
      rw [← this _ a1]
    have h3 := N.straight hl rfl (.inl rfl)
    have h4 : within (maxS g) (W.pc t (i + 1)) = true := by
      change within (maxS g) (W.st t (i + 1)).pc = true
      rw [h3, show (W.st t i).pc = maxL g from h1]; exact a2
    have hsh : shutS (maxS g) = true := by
      match g, hg with
      | 0, _ => exact shut0
      | 1, _ => exact shut1
      | 2, _ => exact shut2
      | 3, _ => exact shut2
    have := shut_in hsh hij hj h4
    rw [h2, a3] at this; cases this
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key h hj h1 h2).elim
  · exact h
  · exact (key h hi h2 h1).elim

/-- **A thread that has ended has been at its line.** -/
theorem max_done {t : Thread k} (hp : W.Past t (W.runs t).length) (he : len ≤ (W.last t).pc) (hf : ∀ (i : Nat) (r : Rec), (W.runs t)[i]? = some r → r.fails = false) : ∃ i < (W.runs t).length, W.pc t i = maxL (t.2.val / 128) := by
  have T := W.way t
  have hlast : len ≤ W.pc t (W.runs t).length := by change len ≤ (W.st t _).pc; rw [T.last]; exact he
  have hg : t.2.val / 128 < 4 := by have := W.set.tid t; omega
  obtain ⟨n, hn⟩ : ∃ n, (W.runs t).length = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0, show W.pc t 0 = 0 from T.pc0] at hlast; revert hlast; decide
  have hil : n < (W.runs t).length := by omega
  have N := W.nx (List.getElem?_eq_getElem hil)
  have hfn := hf n _ (List.getElem?_eq_getElem hil)
  rw [hn] at hlast
  have hend : W.pc t n = 5923 ∨ W.pc t n = 5929 := by
    have h0 := List.all_eq_true.1 ends _ (List.mem_range.2 N.lt)
    change len ≤ (W.st t (n + 1)).pc at hlast
    obtain ⟨g, i, hl⟩ : ∃ g i, line (W.st t n).pc = (g, i) := ⟨_, _, rfl⟩
    rw [hl] at h0
    split at h0
    · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h0; exact h0
    · rw [Nat.beq_eq] at h0; exact absurd h0 (W.no_trap hil (hp.mono hil.le))
    · rename_i q heq; cases heq
      simp only [hl, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      split at h3
      · rename_i heq; cases heq
        have := (N.goes hl).1; omega
      · rename_i heq; cases heq
        obtain ⟨_, -, h4, -⟩ := N.branch hl
        split at h4 <;> omega
      · cases h3
    · rename_i heq; cases heq
      rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h0
      have := N.straight hl h0.1 (.inr hfn); omega
  have hp' := hp.mono hil.le
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0, show W.pc t 0 = 0 from T.pc0] at hend; omega
  subst hm
  have hwp : wp t = t.2.val / 32 := rfl
  have hw16 := W.wp_lt t; have hr2 := rk_lt t
  have hend : W.pc t (m + 1) = 5923 := by
    refine hend.resolve_right fun h => ?_
    have := role hil hp' (by rw [h]; decide)
    rw [h, exits_at.2, Nat.zero_testBit] at this; cases this
  obtain ⟨-, h1⟩ := T.came (i := m) (by omega) N.lt
  rw [show (W.st t (m + 1)).pc = 5923 from hend] at h1
  replace h1 : W.pc t m ∈ predT 5923 := h1
  have h2 := List.all_eq_true.1 exits_at.1 _ h1
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have hm' : m < (W.runs t).length := by omega
  have hrl := role hm' (hp.mono hm'.le) h2.1.1
  have h3 := List.all_eq_true.1 h2.2 (2 * wp t + rk t) (List.mem_range.2 (by omega))
  rw [hrl, Bool.not_true, Bool.false_or, show (2 * wp t + rk t) / 8 = t.2.val / 128 by omega] at h3
  have hml : W.pc t m < len := by unfold len; omega
  have back : ∀ {K : Nat} {D : List (Nat × Nat)}, domOk K D = true → within D (W.pc t m) = true → ∃ i < m, W.pc t i = K := fun h4 h5 => by
    obtain ⟨i, h6, h7, -⟩ := T.since_dom h4 hm'.le h5 hml
    exact ⟨i, h6, h7⟩
  generalize hq : t.2.val / 128 = g at hg h3 ⊢
  match g, hg with
  | 0, _ => obtain ⟨i, h4, h5⟩ := back dom0 h3; exact ⟨i, by omega, h5⟩
  | 2, _ => obtain ⟨i, h4, h5⟩ := back dom2 h3; exact ⟨i, by omega, h5⟩
  | 3, _ => obtain ⟨i, h4, h5⟩ := back dom2 h3; exact ⟨i, by omega, h5⟩
  | 1, _ =>
    obtain ⟨i, h4, h5⟩ := back dom1 h3
    have h6 := potR_at (t := t) (pot1 (2 * wp t + rk t) (List.mem_range'_1.2 (by omega))) (i := i) (by omega) (hp.mono (by omega)) (a := 1) (by rw [h5]; decide) (by rw [h5]; rfl)
    have h7 : cnt (W.st t) 245 i ≠ 0 := by
      intro h8; simp [weigh, h8] at h6
    obtain ⟨x, h8⟩ := Nat.exists_eq_succ_of_ne_zero h7
    obtain ⟨i', h9, h10, -⟩ := T.last_visit h8
    exact ⟨i', by omega, h10⟩

/-- **The words of a group's rounds.** -/
theorem safe_wg (W : World k d C) {N : Nat → Nat} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) (c g : Nat) : Safe W (.wg c g) := by
  classical
  have fin : Set.Finite {e | ¬W.H.IsInit e} := W.he.finite_noninitial
  let bit : W.E → Nat := fun e => match W.H.ev e with | .own t .. => t.2.val % 128 | _ => 0
  obtain ⟨A, hA⟩ : ∃ A : Finset W.E, ∀ a, a ∈ A ↔ ¬W.H.IsInit a ∧ W.H.In a (.wg c g) := by
    have : Set.Finite {e | ¬W.H.IsInit e ∧ W.H.In e (.wg c g)} := fin.subset fun e h => h.1
    exact ⟨this.toFinset, fun a => by simp⟩
  have at_ : ∀ {a}, a ∈ A → _ := fun {a} h => wg_event ((hA a).1 h).2 ((hA a).1 h).1
  have hbit : ∀ {a : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {y : Ev Loc}, W.H.ev a = .own t r j y → bit a = t.2.val % 128 := fun h => by simp only [bit, h]
  have hmask : ∀ b, (2 ^ 128 - 1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one 128 b
  have ini : ∀ w, W.H.IsInit w → W.H.In w (.wg c g) → W.H.wv w = .wg 0 0 := fun w ⟨l, v, hw⟩ hl => by
    obtain rfl : l = .wg c g := by simpa [Exec.In, Exec.fp, hw, eq_comm] using hl
    simp [Exec.wv, hw, W.he.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  obtain ⟨R1, R2⟩ := Exec.register_round (G := W.H) W.ha (l := .wg c g) (A := A) (site := maxL g) (mask := 2 ^ 128 - 1) (bit := bit) ini
    (fun w _ hl => (Classical.em (W.H.IsInit w)).imp_right fun h => (hA w).2 ⟨h, hl⟩)
    (fun a ha => by
      obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := at_ ha
      exact ⟨t, (t, i), 2, v, by rw [hbit D]; exact D⟩)
    (fun a ha => by
      obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := at_ ha
      rw [hbit D, hmask]; exact decide_eq_true (Nat.mod_lt _ (by decide)))
    (fun a ha b hb he => by
      obtain ⟨t, i, v, rc, hc, hq, hr, -, hpc, ⟨y, h2⟩, D⟩ := at_ ha
      obtain ⟨t', i', v', rc', hc', hq', hr', -, hpc', -, D'⟩ := at_ hb
      rw [hbit D, hbit D'] at he
      obtain rfl : t = t' := Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by omega))
      have hg : g < 4 := by have := W.set.tid t; omega
      obtain rfl := max_once hg (List.getElem?_eq_some_iff.1 hr).1 (List.getElem?_eq_some_iff.1 hr').1 hpc hpc'
      exact own_one hr h2 D D')
  have mode : ∀ {a : W.E}, ¬W.H.IsInit a → W.H.In a (.wg c g) → W.H.Reads a ∧ W.H.obj a = true ∧ W.H.fp a = [.wg c g] := fun hi hl => by
    obtain ⟨t, i, v, rc, -, -, -, -, -, -, D⟩ := wg_event hl hi
    exact ⟨by simp [Exec.Reads, acc?, D, Op.reads], by simp [Exec.obj, acc?, D, Op.obj, Upd.obj], by simp [Exec.fp, D, Ev.fp]⟩
  refine .resource (by rw [W.he.space]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩)
    (fun {a} hi hl => R1 a ((hA a).2 ⟨hi, hl⟩)) fun hdone a hw hi hl hlast => ?_
  rw [R2 ?_ a ((hA a).2 ⟨hi, hl⟩) hlast]; rfl
  obtain ⟨t0, -, -, -, hc, hq, -⟩ := wg_event hl hi
  intro b hb
  rw [hmask, decide_eq_true_eq] at hb
  have hn := W.set.nthreads
  have hq4 : g < 4 := by have := W.set.tid t0; omega
  let t : Thread k := (t0.1, ⟨128 * g + b, by rw [hn]; omega⟩)
  have hf : ∀ (u : Thread k) (i : Nat) (r : Rec), (W.runs u)[i]? = some r → r.fails = false := fun u i r hr => W.fine_all TN hr (W.done_of hx u i)
  have hnc : ∀ u, ((k.prog d).env u).NoCancel := W.set.noCancel
  choose z hz hzend using hdone.run fun u i c => hdone.not_cancels hnc u i c
  choose st ρ T using fun u => W.set.taped u (run_issues (hz u))
  let W' : World k d C := { W with last := z, st := st, ρ := ρ, tape := T }
  have hend : len ≤ (W'.last t).pc := by
    have h1 : (env k d t).code[(z t).pc]? = none := hzend t
    rw [List.getElem?_eq_none_iff, W.set.length] at h1; exact h1
  obtain ⟨i, hi, hpc⟩ := max_done (W := W') (t := t) (fun m _ => W'.done_of hx t m) hend (hf t)
  have htg : t.2.val / 128 = g := by change (128 * g + b) / 128 = g; omega
  have htb : t.2.val % 128 = b := by change (128 * g + b) % 128 = b; omega
  rw [htg] at hpc
  have hr := List.getElem?_eq_getElem hi
  have N := W'.nx hr
  have hl : line (W'.st t i).pc = ((line (maxL g)).1, .setmaxnreg) := by
    rw [show (W'.st t i).pc = maxL g from hpc]
    have : ∀ p ∈ maxLs, (line p).2 = .setmaxnreg := by decide +kernel
    rw [← this _ (maxS_at g hq4).1]
  have hg0 : (line (maxL g)).1 = none := (by decide +kernel : ∀ p ∈ maxLs, (line p).1 = none) _ (maxS_at g hq4).1
  rw [hg0] at hl
  have hv : Valid (env k d t) (W'.st t i) (W'.runs t)[i] (W'.st t (i + 1)) := maxn_valid N hl
  have hff := hf t i _ hr
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨l, hl', h1⟩ := h1
  obtain rfl : Loc.wg t.1 (t.2 / 128) = l := Option.some.inj hl'
  have hown : ∃ y v, (W'.runs t)[i].own[2]? = some [y] ∧ y = .acc ⟨[.wg t.1 (t.2 / 128)], .rmw .weak v none (told.own 2)⟩ := by
    rcases meet_two (by fullmask) h1 with ⟨l2, h3⟩ | h3
    · rw [h3]; exact ⟨_, _, rfl, rfl⟩
    · rw [StepOut.fails, h3] at hff; simp at hff
  obtain ⟨y, u, h3, rfl⟩ := hown
  obtain ⟨a', ha'⟩ := hx.own_event (t := t) (i := i) (k := 2) (j := 0) ((own_of hr).2 (by rw [h3]; rfl))
  refine ⟨a', (hA a').2 ⟨not_init_own ha', ?_⟩, by rw [hbit ha', htb]⟩
  simp only [Exec.In, Exec.fp, ha', Ev.fp, htg]
  rw [List.mem_singleton]; exact congrArg (Loc.wg · g) hc.symm
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_wg
#print axioms Lachesis.MegaMoe.safe_bar
