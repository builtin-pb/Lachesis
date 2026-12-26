import Kernels.MegaMoe.LoadN1
import Kernels.MegaMoe.GNum
import Kernels.MegaMoe.Told5
import Kernels.MegaMoe.PoolU

/-! # What memory holds outside the barriers is numbers

A thread's store is a number, and so is an addition to one; a copy brings what it has read, which was written before. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- A place of the device's memory, or of a block's array between its counters and its barriers. -/
def Bytes (l : Loc) : Prop := (∃ a x, l = .heap a x) ∨ ∃ c o, 1024 ≤ o ∧ o < 205632 ∧ l = sm c o

/-- A bulk copy reads in the device's memory, or in its block's array. -/
theorem bulk_from : ((List.range len).all fun p => match line p with | (_, .cpBulk _ sw ..) => decide (sw = .sp .global ∨ sw = .sp .shared) | _ => true) = true := by decide +kernel
/-- The copies out of a warp's place read in the places. -/
theorem outs_near : (rowOuts.all fun p => match line p with
  | (none, .cpBulk (.sp .global) (.sp .shared) _ src (.bytes n) _ none false) => Nat.ble 24 p && ((rd (bankAt p) n).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble v 16384) && (rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => Nat.ble (r * 2 ^ 24 + 2048) v && Nat.ble v (r * 2 ^ 24 + 1024 + 32768)
  | _ => false) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
/-- A barrier's word lies on its size. -/
theorem word8 (h : Setup k d C) {t : Thread k} {sp : Win} (hs : sp = .sp .shared ∨ sp = .cluster) {v : Nat} {l : Loc} (hl : (env k d t).locate sp 8 v = some l) : v % 8 = 0 := by
  have key : ∀ {c u x : Nat} {l : Loc}, (d.vars k.dyn).locate c u .shared 8 x = some l → x % 8 = 0 := fun {c u x l} hl => by
    rw [Vars.locate, h.sharedVars] at hl
    simp [smemVar] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    have h1' : 1024 ≤ x := h1.1
    omega
  rcases hs with rfl | rfl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) 8 v = _ at hl
    simp only [Vars.locateIn] at hl
    split at hl
    · have : v % 2 ^ 24 % 8 = 0 := key hl; omega
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster 8 v = _ at hl
    simp only [Vars.locateIn] at hl
    split at hl
    · have : v % 2 ^ 24 % 8 = 0 := key hl; omega
    · cases hl

/-- A line under a guard starts no unit. -/
theorem unit_guard {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (none_ : r.unit = [] → False) : g = none := by
  cases g with
  | none => rfl
  | some g =>
    exfalso
    have hg := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
    rw [hl] at hg
    unfold Valid at hv
    rw [N.fetch, hl] at hv
    obtain ⟨told, pick, hv1⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv1
    obtain ⟨gb, -, hv1⟩ := hv1
    cases gb with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1; exact none_ (by rw [← hv1.1])
    | true =>
      simp only [↓reduceIte] at hv1
      cases i <;> first
        | (cases hg; done)
        | (simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1
           casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = r›]))

namespace World

/-- **What a thread itself writes in shared memory**, but for its counters and its barriers, is a number. -/
theorem own_store (TN : Totals W N) {e : W.E} {t : Thread k} {i j c o : Nat} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hw : b.op.writes = true) (hl : sm c o ∈ b.fp) (h1 : 1024 ≤ o) (h2 : o < 205632) : ∃ sem n, b.op = .write sem n := by
  have hle : W.H.In e (sm c o) := by simpa only [Exec.In, Exec.fp, he, Ev.fp] using hl
  have hwe : W.H.Writes e := by
    rcases b with ⟨f, op⟩; cases op <;> simp [Exec.Writes, Exec.acc?, he, Op.writes, Op.mapR] at hw ⊢
  have hno : objLine (W.pc t i) = false := by
    rcases shut TN (lo := 1024) (hi := 205632) (Ls := (List.range len).filter fun p => !objLine p) (fun p hp => by
      rcases obj_lines hp with h | h
      · exact .inl (List.mem_filter.2 ⟨List.mem_range.2 hp, by simp [h]⟩)
      · exact .inr ⟨_, fun _ _ h => h, h⟩) (by decide) (by decide) hle (not_init_own he) (.inr hwe) h1 h2 with ⟨t', i', -, -, h3, e0, j', y, h4, h5⟩ | ⟨i0, b', h3, -⟩
    · rcases h5 with rfl | h5
      · rw [he] at h4; cases h4
        simpa using (List.mem_filter.1 h3).2
      · simp [Exec.issueOf, he] at h5
    · rw [he] at h3; cases h3
  obtain ⟨i1, n, rc, e1, hr, hx⟩ := own_pos he
  cases e1
  have hv := valid_of_ev he (by simp) hr
  have Nx := W.nx hr
  obtain ⟨g, I, hln⟩ : ∃ g I, line (W.pc t i) = (g, I) := ⟨_, _, rfl⟩
  obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 hx
  have h8 := List.mem_of_getElem? h8
  have h9 := List.mem_of_getElem? h9
  obtain rfl := bare Nx hv hln h8
  have hh : Holds rc b.fp true := .inl ⟨st, h8, b, h9, rfl, by simp [hw]⟩
  have quiet : (∀ st ∈ rc.own, ∀ b, Ev.acc b ∉ st) → ∃ sem n, b.op = .write sem n := fun h => (h st h8 b h9).elim
  unfold objLine at hno
  rw [hln] at hno
  cases hsp : special I with
  | false =>
    obtain ⟨x, hx, hxw, -⟩ := tap_ok W.set Nx hln hsp hh hl
    have hxw := hxw rfl
    obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
    cases I with
    | st sem sp n a xs =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨v, -, ls, -, ys, -, rfl, -⟩ := hst
      simp only [List.mem_singleton] at h8; subst h8
      obtain ⟨⟨l, j⟩, -, h6⟩ := List.mem_map.1 h9
      injection h6 with h6; subst h6; exact ⟨_, _, rfl⟩
    | stAsync n a xs mb =>
      obtain ⟨v, q, ls, ys, lm, u, -, -, -, -, -, h3⟩ := Nx.rec_async hln hv
      exact quiet (by rw [h3]; simp)
    | atom | red | arrive | mbInit | alloc => cases hno
    | ld sem sp n ds a => exfalso; rcases sp with _ | z | _ <;> first | (cases hx; done) | (cases z <;> cases hx <;> first | cases hxw; done | (rename_i h; cases h)) | (cases hx <;> first | cases hxw; done | (rename_i h; cases h))
    | spin sem sp n x a body p pos => exfalso; rcases sp with _ | z | _ <;> first | (cases hx; done) | (cases z <;> cases hx <;> first | cases hxw; done | (rename_i h; cases h)) | (cases hx <;> first | cases hxw; done | (rename_i h; cases h))
    | waitLoop => exfalso; cases hx <;> first | cases hxw; done | (rename_i h; cases h)
    | _ => cases hx
  | true =>
    obtain ⟨-, hs⟩ := sm_special W.set Nx hv hln hsp hh hl
    cases I with
    | cpBulk dw sw dst src sz mb cm gg =>
      obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
        have := List.all_eq_true.1 forms_ok (W.pc t i) (List.mem_range.2 Nx.lt)
        rw [hln] at this
        cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases this
      obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
      obtain ⟨_, _, _, -, -, -, h3, -⟩ := Lie.bulk_units hst
      exact quiet h3
    | commit a m =>
      obtain ⟨q, _, _, _, _, rfl, -⟩ := hs
      obtain ⟨_, _, _, -, -, -, h3⟩ := Nx.rec_commit hln hv
      exact quiet (by rw [h3]; simp)
    | stmatrix n tr a xs =>
      obtain ⟨_, ws, _, _, rest, _, -, h3, h4⟩ := Nx.rec_stm hln hv
      rcases meet_in h3 h8 h9 with ⟨h5, -⟩ | ⟨st', h5, h6⟩
      · rw [h5, List.mem_singleton, sm_def] at hl; cases hl
      · rcases h4 with rfl | ⟨ls, -, rfl⟩
        · cases h5
        · rw [List.mem_singleton] at h5; subst h5
          obtain ⟨_, -, h9⟩ := List.mem_map.1 h6
          injection h9 with h9; subst h9; exact ⟨_, _, rfl⟩
    | alloc => cases hno
    | _ => cases hs

/-- **What a copy brings to such a place, its unit has read at such places.** -/
theorem copy_src (TN : Totals W N) {e i0 q : W.E} {fp : List Loc} (he : W.H.ev e = .unit i0 ⟨fp, .copy q⟩) {l : Loc} (hl : l ∈ fp) (hB : Bytes l) :
    W.H.Reads q ∧ ¬W.H.Writes q ∧ W.H.SameUnit q e ∧ ∀ l', W.H.In q l' → Bytes l' := by
  obtain ⟨name, hinj, h2⟩ := W.named
  obtain ⟨t, n, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 he
  obtain ⟨hv, un, h8, h9⟩ := unit_valid h4 h5
  have Nx := W.nx h4
  obtain ⟨h10, h11⟩ := Access.mk.inj h7
  obtain ⟨c, hc, hq⟩ : ∃ c, b0.op = .copy c ∧ name q = .unit t n u c := by
    cases ho : b0.op <;> rw [ho] at h11 <;> simp [Op.mapR] at h11
    exact ⟨_, rfl, h11⟩
  have hbu := List.mem_of_getElem? h8
  have hbb := List.mem_of_getElem? h9
  obtain ⟨c', b1, o, v, h12, h13, h14⟩ : ∃ (c' : Nat) (b1 : Access Loc Nat .unit) (o : AsyncOperand) (v : Val), b0.op = .copy c' ∧ un[c']? = some b1 ∧ b1.op = .read .weak (.feed o) v := by
    rcases unit_shape W.set Nx hv hbu hbb with ⟨_, _, h12⟩ | ⟨_, h12⟩ | h | ⟨⟨_, _, h12⟩, -⟩
    · rw [hc] at h12; cases h12
    · rw [hc] at h12; cases h12
    · exact h
    · rw [h12] at hc; cases hc
  rw [hc] at h12; cases h12
  -- the read's event
  obtain ⟨b, i1, hqe, hbf, hbo⟩ : ∃ (b : Access Loc W.E .unit) (i1 : W.E), W.H.ev q = .unit i1 b ∧ b.fp = b1.fp ∧ b.op = .read .weak (.feed o) v := by
    have h15 := h2 q
    rw [hq] at h15
    simp only [Prog.evAt, h4, h8, h13, Option.bind_some, Option.map_some, Option.some.injEq] at h15
    cases hev : W.H.ev q with
    | init l v => rw [hev] at h15; cases h15
    | own t r k x => rw [hev] at h15; cases h15
    | unit i1 b =>
      rw [hev] at h15
      simp only [Event.mapE] at h15
      injection h15 with h16 h17
      injection h17 with h18 h19
      refine ⟨b, i1, rfl, h18.symm, ?_⟩
      rw [h14] at h19
      rcases b with ⟨f, op⟩
      cases op <;> simp [Op.mapR] at h19 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨rfl, rfl, rfl⟩
  have hb1 := List.mem_of_getElem? h13
  obtain rfl : i1 = i0 := by
    obtain ⟨t', n', u', j', _, _, g1, -, -, g2, -⟩ := Prog.unit_name h2 hqe
    rw [hq] at g1; cases g1
    exact hinj (g2.trans h6.symm)
  have hqr : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, hqe, hbo, Op.reads]
  have hqw : b.op.writes = false := by rw [hbo]; rfl
  refine ⟨hqr, by simp [Exec.Writes, Exec.acc?, hqe, hbo, Op.writes], ⟨i1, by simp [Exec.issueOf, hqe], by simp [Exec.issueOf, he]⟩, ?_⟩
  -- the line
  obtain ⟨-, -, -, -, -, -, y, k1, -, k3, -⟩ := unit_pos he
  have hroot : ∃ y, W.H.ev i1 = .own t (t, n) 0 y := by
    have := h2 i1
    rw [h6] at this
    simp only [Prog.evAt, Option.map_eq_some_iff] at this
    obtain ⟨x, -, h⟩ := this
    cases h11 : W.H.ev i1 with
    | own t' r' j' x' => rw [h11] at h; simp only [Event.mapE] at h; injection h with a1 a2 a3 a4; subst a1 a2 a3; exact ⟨_, rfl⟩
    | init => rw [h11] at h; cases h
    | unit => rw [h11] at h; cases h
  obtain ⟨y0, hroot⟩ := hroot
  have hp := past_of hroot
  have hln : ∃ dw sw dst src sz mb, line (W.pc t n) = (none, .cpBulk dw sw dst src sz mb none false) := by
    rcases hB with ⟨a, x, rfl⟩ | ⟨c', o', g1, g2, rfl⟩
    · obtain ⟨t', i', _, _, _, _, dw, sw, dst, src, sz, mb, -, -, -, -, -, g3, -, g4, -⟩ := unit_copy he (by simpa only [Exec.In, Exec.fp, he] using hl)
      rw [hroot] at g3; cases g3
      exact ⟨dw, sw, dst, src, sz, mb, g4⟩
    · obtain ⟨g, I, hln⟩ : ∃ g I, line (W.pc t n) = (g, I) := ⟨_, _, rfl⟩
      have hh : Holds rc fp true := .inr ⟨un, hbu, b0, hbb, h10.symm, by simp [hc, Op.writes]⟩
      have none_ : rc.unit = [] → False := fun h => by rw [h] at hbu; cases hbu
      cases hsp : special I with
      | false =>
        exfalso
        obtain ⟨x, hx, -⟩ := tap_ok W.set Nx hln hsp hh hl
        obtain rfl := unit_guard Nx hv hln none_
        obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
        cases I with
        | stAsync n a xs mb =>
          obtain ⟨v, q, ls, ys, lm, u, -, -, -, -, -, h3⟩ := Nx.rec_async hln hv
          rw [h3, List.mem_singleton] at hbu; subst hbu
          rcases List.mem_append.1 hbb with h4 | h4
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h4; cases hc
          · rw [List.mem_singleton.1 h4] at hc; cases hc
        | st | ld | atom | red | arrive | mbInit | spin | waitLoop =>
          simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
          casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = rc›])
        | _ => cases hx
      | true =>
        obtain ⟨rfl, hs⟩ := sm_special W.set Nx hv hln hsp hh hl
        cases I with
        | cpBulk dw sw dst src sz mb cm gg =>
          obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
            have := List.all_eq_true.1 forms_ok (W.pc t n) (List.mem_range.2 Nx.lt)
            rw [hln] at this
            cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases this
          exact ⟨_, _, _, _, _, _, hln⟩
        | commit a m =>
          obtain ⟨q, _, _, _, _, rfl, -⟩ := hs
          obtain ⟨_, _, _, -, -, h3, -⟩ := Nx.rec_commit hln hv
          obtain ⟨⟨⟨dw, ad⟩, u⟩, -, h6⟩ := mapM_mem h3 _ hbu
          obtain ⟨_, -, h6⟩ := bind_iff.1 h6
          obtain ⟨_, -, h6⟩ := bind_iff.1 h6
          cases h6
          rw [List.mem_singleton.1 hbb] at hc; cases hc
        | stmatrix n tr a xs =>
          obtain ⟨told, _, _, _, _, _, ⟨_, _, _, _, _, -, h3⟩, -⟩ := hs
          exact (none_ (MegaMoe.meet_unit h3)).elim
        | alloc =>
          exfalso
          obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
          simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
          casesm* _ ∧ _, ∃ _, _
          obtain ⟨_, -, hst⟩ := tcStep_iff (by assumption)
          exact none_ (MegaMoe.meet_unit hst)
        | _ => cases hs
  obtain ⟨dw, sw, dst, src, sz, mb, hln⟩ := hln
  obtain ⟨told, pick, hst⟩ := Nx.step_of hln hv
  have hsw : sw = .sp .global ∨ sw = .sp .shared := by
    have ho := List.all_eq_true.1 bulk_from _ (List.mem_range.2 Nx.lt)
    rw [show line (W.st t n).pc = _ from hln] at ho
    exact of_decide_eq_true ho
  have heap : ∀ {al v : Nat} {l' : Loc}, (env k d t).locate (.sp .global) al v = some l' → Bytes l' := fun h => by
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ((locGl W.set).1 h); exact .inl ⟨_, _, rfl⟩
  have place : (∀ l' ∈ b1.fp, (∃ a x, l' = Loc.heap a x) ∨ ∃ c o, l' = sm c o) := by
    obtain ⟨vd, vs, vm, -, -, -, -, M, -, hu⟩ := Lie.bulk_units hst
    intro l' hl'
    rcases hu un hbu b1 hb1 with ⟨-, -, g1⟩ | ⟨ps, -, ⟨-, g1⟩ | ⟨g1 | g1, -⟩⟩ | ⟨_, _, _, -, -, g1⟩
    · obtain ⟨_, -, g2⟩ := mem_bytes g1 hl'
      rcases heap g2 with g3 | ⟨c, o, -, -, g3⟩ <;> [exact .inl g3; exact .inr ⟨c, o, g3⟩]
    · obtain ⟨_, -, _, -, g2⟩ := g1 l' hl'
      rcases hsw with rfl | rfl
      · rcases heap g2 with g3 | ⟨c, o, -, -, g3⟩ <;> [exact .inl g3; exact .inr ⟨c, o, g3⟩]
      · obtain ⟨o, -, -, g3⟩ := W.set.own_inv t g2; exact .inr ⟨_, o, g3⟩
    · obtain ⟨_, _, _, _, g1, -⟩ := g1; rw [h14] at g1; cases g1
    · rw [h14] at g1; cases g1
    · rw [g1] at h14; cases h14
  intro l' hl'
  have hl1 : l' ∈ b.fp := by simpa only [Exec.In, Exec.fp, hqe] using hl'
  rcases place l' (hbf ▸ hl1) with h | ⟨c', o', rfl⟩
  · exact .inl h
  obtain ⟨t', i', y', g1, -, -, -, g5 | g5⟩ := feeds TN hqe hqw hl1
  swap
  · exact .inr ⟨c', o', by omega, by omega, rfl⟩
  rw [hroot] at g1; cases g1
  have hk := List.all_eq_true.1 outs_near _ g5
  rw [hln] at hk
  split at hk
  swap
  · cases hk
  rename_i heq
  cases heq
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hk
  obtain ⟨⟨h24, hkn⟩, hks⟩ := hk
  obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, -, hvs, -, hps, hls, -, -, hsg, hrc⟩ := Nx.rec_bulk hln hv (.inl ⟨_, rfl⟩)
  have hu1 : (rc.unit[u]?).bind (·[c]?) = some b1 := by rw [h8]; exact h13
  rcases mem_copy hrc hu1 with ⟨u2, q9⟩ | q9 | ⟨q9, -⟩ | ⟨q9, -⟩
  swap
  · exfalso
    cases hsg' : sg with
    | none => rw [hsg'] at q9; cases q9
    | some z =>
      rw [hsg'] at q9; cases Option.mem_toList.1 q9
      rw [hsg'] at hsg
      cases vm with
      | none => cases hsg
      | some m =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hsg
        obtain ⟨_, ⟨l1, -, rfl⟩, h⟩ := hsg
        cases h; cases h14
  swap
  · rw [h14] at q9; cases q9
  swap
  · rw [h14] at q9; cases q9
  have hl2 : sm c' o' ∈ ls := by rw [hbf, q9] at hl1; exact hl1
  obtain ⟨v1, g6, g7⟩ := mapM_mem hls _ hl2
  obtain ⟨p1, g3, g4⟩ := List.mem_filterMap.1 g6
  obtain ⟨g3, -⟩ := List.mem_filter.1 g3
  unfold Env.copies at hps
  obtain ⟨kv, hkv, hps⟩ := bind_iff.1 hps
  obtain ⟨_, -, hps⟩ := bind_iff.1 hps
  cases hps
  obtain ⟨j', hj', rfl⟩ := List.mem_map.1 g3
  cases g4
  obtain ⟨o2, g8, g9, g10⟩ := W.set.own_inv t g7
  obtain ⟨rfl, rfl⟩ := sm_inj g10
  have hi := (List.getElem?_eq_some_iff.1 h4).1
  obtain ⟨tm, e1, e2⟩ := (Option.any_eq_true _ _).1 hks
  obtain ⟨_, e3, -⟩ := tried hi hp h24 e2
  obtain ⟨tn, e4, e5⟩ := (Option.any_eq_true _ _).1 hkn
  obtain ⟨_, e6, -⟩ := tried hi hp h24 e5
  rw [rd_ok Nx.win Nx.lt32 Nx.on.2 e1] at hvs
  rw [rd_ok Nx.win Nx.lt32 Nx.on.2 e4] at hkv
  rw [Option.some.inj hvs, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at e3
  rw [Option.some.inj hkv, ble_dec, decide_eq_true_eq] at e6
  rw [adr_def] at g9
  have hj' := List.mem_range.1 hj'
  have : rk t = t.1.val % 2 := rfl
  exact .inr ⟨_, o', by omega, by omega, rfl⟩

/-- **What is written there is a number.** -/
theorem bytes_num (TN : Totals W N) : ∀ e : W.E, ¬W.H.IsInit e → W.H.Writes e → (∃ l, W.H.In e l ∧ Bytes l) → ∃ n, W.H.wv e = .num n := by
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => ¬W.H.IsInit e → W.H.Writes e → (∃ l, W.H.In e l ∧ Bytes l) → ∃ n, W.H.wv e = .num n) (fun e ih hi hw ⟨l, hl, hB⟩ => ?_) e
  have src : ∀ {q : W.E}, W.H.Reads q → (∀ l', W.H.In q l' → Bytes l') → (∀ w l', W.H.rf w l' q → W.H.Before w e) → ∃ n, W.H.rv q = .num n := fun {q} hr hBq hbef => by
    refine (W.ha.wf.rv_wf q hr).number fun w l' hrf => ?_
    obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · obtain ⟨l0, v, hz⟩ := hiw
      obtain rfl : l0 = l' := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl1
      simp only [Exec.wv, hz, W.he.initial_value hz, Exec.acc?]
      rcases hBq _ hl2 with ⟨a, x, rfl⟩ | ⟨c, o, -, -, rfl⟩
      · exact KLaunch.init_byte_obj k d (l := .heap _ _) (p := none) (by simp [Loc.ByteAt])
      · exact KLaunch.init_byte_obj k d (l := sm c o) (p := some (c, none)) (by rw [sm_def]; simp [Loc.ByteAt])
    · obtain ⟨n, hn⟩ := ih w (hbef w l' hrf) hiw hiw hw' ⟨l', hl1, hBq l' hl2⟩
      rw [hn]; rfl
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j y =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases y with
    | acc b =>
      have hbw : b.op.writes = true := by
        rcases b with ⟨f, op⟩; cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at hw ⊢
      have num : ∀ {sem n}, b.op = .write sem n → ∃ n, W.H.wv e = .num n := fun {sem n} h => ⟨n, by rcases b with ⟨fp, op⟩; simp only at h; subst h; simp [Exec.wv, hev, Exec.acc?, Op.mapR]⟩
      rcases hB with ⟨a, x, rfl⟩ | ⟨c, o, h1, h2, rfl⟩
      swap
      · obtain ⟨_, _, h⟩ := own_store TN hev hbw (by simpa only [Exec.In, Exec.fp, hev, Ev.fp] using hl) h1 h2
        exact num h
      rcases dev_use TN hl hi with ⟨t', i', j', b', rc', h1, h2, hv, -, ⟨st, h3, h4⟩, hg, h5, h6, -⟩ | ⟨⟨_, _, h⟩, -⟩
      swap
      · rw [hev] at h; cases h
      rw [hev] at h1; cases h1
      rcases h5 with h | ⟨sem, n, h⟩ | ⟨sm, a, xs, w, bk, v0, h⟩
      · rw [hbw] at h; cases h
      · exact num h
      rcases b with ⟨fp, op⟩
      simp only at h; subst h
      have hrd : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]
      obtain ⟨y', v', -, -, e3⟩ := store_fp W.set (W.nx h2) hv (g := (line (W.pc t i)).1) (i := (line (W.pc t i)).2) rfl (h6 rfl) h3 h4
      obtain ⟨n, hn⟩ := src hrd (fun l' hl' => by
        obtain ⟨_, -, h7⟩ := e3 l' (by simpa only [Exec.In, Exec.fp, hev, Ev.fp] using hl')
        obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h7; exact .inl ⟨_, _, rfl⟩) fun w l' hrf => .single (.inr (.inr ⟨_, hrf⟩))
      have hv0 : v0 = .num n := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using hn
      subst hv0
      exact ⟨_, by simp only [Exec.wv, hev, Exec.acc?, Op.mapR, Upd.eval]; rfl⟩
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i0 b =>
    obtain ⟨t, i, u, m, rc, b0, x, hr, g2, g3, g4, g5, -, g7, g8, -, g10⟩ := unit_pos hev
    obtain ⟨un, h1, h2⟩ := Option.bind_eq_some_iff.1 g2
    have hbw : b0.op.writes = true := by
      rw [← g8]; rcases b with ⟨f, op⟩; cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw ⊢
    have hv := valid_ev TN g3
    have hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by rw [List.getElem?_eq_getElem (ev_lt g3)] at hr; cases hr; exact hv
    have hlb : l ∈ b0.fp := by rw [← g5]; simpa only [Exec.In, Exec.fp, hev] using hl
    rcases unit_shape W.set (W.nx hr) hv (List.mem_of_getElem? h1) (List.mem_of_getElem? h2) with ⟨_, _, h⟩ | ⟨n, h⟩ | ⟨c, _, _, _, h, -⟩ | ⟨-, -, hn⟩
    · rw [h] at hbw; cases hbw
    · have h := (g10 _ _).1 h
      exact ⟨n, by simp [Exec.wv, Exec.acc?, hev, h]⟩
    · obtain ⟨fp, op⟩ := b
      obtain ⟨q, rfl⟩ : ∃ q, op = .copy q := by
        cases op with
        | copy q => exact ⟨q, rfl⟩
        | read => rw [h] at g8; cases g8
        | write s v => have := (g10 s v).2 rfl; rw [h] at this; cases this
        | rmw s q w v => have := g7 s q w v rfl; rw [h] at this; cases this
      obtain ⟨k1, k2, k3, k4⟩ := copy_src TN hev (by simpa only [Exec.In, Exec.fp, hev] using hl) hB
      obtain ⟨n, hn⟩ := src k1 k4 fun w l' hrf => Relation.TransGen.head (.inr (.inr ⟨_, hrf⟩)) (.single (.inr (.inl ⟨k3, k2, hw⟩)))
      exact ⟨n, by simp only [Exec.wv, hev, Exec.acc?]; exact hn⟩
    · exfalso
      obtain ⟨c, o, h3, h4, h5⟩ := named_at (ev_lt g3) (past_of g3) hn
      obtain ⟨_, _, v, v', sp, -, -, h7, h8⟩ := hn
      obtain ⟨c', o', h9, h10, h11⟩ := mb_named W.set h7 h8
      rw [h11] at hlb h5
      rcases hB with ⟨a, x, rfl⟩ | ⟨c1, o1, h12, h13, rfl⟩
      · obtain ⟨_, -, h⟩ := List.mem_map.1 hlb; rw [sm_def] at h; cases h
      · have e1 := mem_mb.1 hlb
        have e2 := mem_mb.1 h5
        have h14 : v' % 8 = 0 := by
          obtain ⟨_, h15, -⟩ := bind_iff.1 h8
          obtain ⟨l0, h15⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h15)
          exact word8 W.set h7 h15
        rw [h10, adr_def] at h14
        omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.bytes_num
