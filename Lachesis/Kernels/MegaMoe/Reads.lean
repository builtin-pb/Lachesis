import Kernels.MegaMoe.Spots

/-! # Which lines read a control word of shared memory themselves -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

theorem spins_global : ((List.range len).all fun p => match (line p).2 with | .spin _ w .. => decide (w = .sp .global) | .alloc a _ => isAt p a [] (fun _ r _ _ => sa r 205936) && Nat.ble 24 p | _ => true) = true := by decide +kernel

/-- A record that is not empty is a line's without a guard. -/
theorem bare (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} {i : Instr Nat} (hln : line s.pc = (g, i)) {st : List (Ev Loc)} (hst : st ∈ r.own) : g = none := by
  cases g with
  | none => rfl
  | some g =>
    exfalso
    have hgd : (∃ q, i = .bra q) ∨ ∃ o x xs, i = .alu o x xs := by
      have := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
      rw [hln] at this
      cases i <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | cases this
    unfold Valid at hv
    rw [N.fetch, hln] at hv
    obtain ⟨told, pick, hv⟩ := hv
    have hr0 : r = ⟨[], []⟩ := by
      simp only [step] at hv
      replace hv := bind_iff.1 hv
      obtain ⟨gb, -, hv⟩ := hv
      cases gb with
      | false => exact (Prod.mk.inj (Option.some.inj hv)).1.symm
      | true =>
        rcases hgd with ⟨q, rfl⟩ | ⟨o, x, xs, rfl⟩
        · exact (Prod.mk.inj (Option.some.inj hv)).1.symm
        · simp only [ite_true, Instr.step] at hv
          replace hv := bind_iff.1 hv
          obtain ⟨_, -, hv⟩ := hv
          replace hv := bind_iff.1 hv
          obtain ⟨_, -, hv⟩ := hv
          exact (Prod.mk.inj (Option.some.inj hv)).1.symm
    rw [hr0] at hst; cases hst

/-- **An access of a thread's own that only reads a byte of shared memory** is a wait's or a load's; an allocation's is at the byte of its address. -/
theorem own_reads (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {i : Instr Nat} (hl : line s.pc = (none, i)) {st : List (Ev Loc)} (hst0 : st ∈ r.own) {b0 : Access Loc Empty .thread} (hb0 : Ev.acc b0 ∈ st) (hw0 : b0.op.writes = false) {c o : Nat} (hm : sm c o ∈ b0.fp) :
    (∃ o0 sc x a ph q body p0 pos hint, i = .waitLoop o0 sc x a ph q body p0 pos hint) ∨ (∃ sem w ds n a, i = .ld sem w n ds a) ∨ ∃ a n v j, i = .alloc a n ∧ s.val (env k d t) a = some v ∧ j < 4 ∧ (env k d t).locate (.sp .shared) 1 (v + j) = some (sm c o) := by
  have hw := List.all_eq_true.1 wr_forms s.pc (List.mem_range.2 N.lt)
  have hsp := List.all_eq_true.1 spins_global s.pc (List.mem_range.2 N.lt)
  rw [hl] at hw hsp
  obtain ⟨fp, hfp⟩ : ∃ fp, b0.fp = fp := ⟨_, rfl⟩
  have hh : Holds r fp false := .inl ⟨st, hst0, b0, hb0, hfp, by simp [hw0]⟩
  rw [hfp] at hm
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k d t) s i' x ord told pick rest so ok = some (r, s') → ∃ st ∈ rest, ∃ b : Access Loc Empty .thread, Ev.acc b ∈ st ∧ sm c o ∈ b.fp ∧ b.op.writes = false := fun h1 => by
    rcases meet_acc h1 hh with h3 | ⟨st, h3, b, h4, h5, h6⟩
    · rw [h3] at hm; exact absurd (List.mem_singleton.1 hm).symm (ns_far.1 _ _ _ _ _ _)
    · exact ⟨st, h3, b, h4, h5 ▸ hm, by simpa using h6⟩
  have tms : ∀ {ss : List (Lachesis.Side Loc)} (_ : (env k d t).sides = some ss) {c' : Lachesis.Side Loc} (_ : c' ∈ ss) {ts : List Nat} {ls ls' : List Loc}, ts.mapM ((env k d t).locate (.sp .tmem) 1) = some ls → ls.mapM c'.tm = some ls' → ∀ l ∈ ls', NS l := fun {_} hs {_} hc {_ _ _} h1 h2 l hl' => by
    obtain ⟨l0, h3, he⟩ := mapM_mem h2 l hl'
    obtain ⟨_, -, h4⟩ := mapM_mem h1 l0 h3
    exact side_ns h hs hc he (tmem_ns h4)
  have iss : ∀ {f : List (Ev Loc)}, r.own = [f] → (∀ x ∈ f, ∃ c, x = .issue c) → False := fun h1 h2 => by
    rw [h1] at hst0; rw [List.mem_singleton.1 hst0] at hb0
    obtain ⟨c, hc⟩ := h2 _ hb0; cases hc
  cases i with
  | cpBulk dw sw dst src sz mb cm g =>
    exfalso
    cases cm with
    | some _ => cases hw
    | none =>
    cases g with
    | true => cases hw
    | false =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vd, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vs, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vm, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨lm, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨cm, hcm, h1⟩ := h1
    obtain rfl : none = cm := Option.some.inj hcm
    clear hcm
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    have h1 := ite_cases h1
    have : r.own = [r.own.headD []] ∨ r.own = [r.own.headD [], [.fail]] := by rcases h1 with h1 | h1 <;> rw [← h1] <;> simp [StepOut.fail]
    have hq : ∀ x ∈ r.own.headD [], ∃ c, x = .issue c := by
      rcases h1 with h1 | h1 <;> rw [← h1] <;> (simp only [StepOut.fail, List.headD_cons, List.cons_append]; intro x hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩)
    rcases this with h4 | h4 <;> rw [h4] at hst0 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hst0
    · subst hst0; obtain ⟨c, hc⟩ := hq _ hb0; cases hc
    · rcases hst0 with rfl | rfl
      · obtain ⟨c, hc⟩ := hq _ hb0; cases hc
      · simp at hb0
  | commit a m =>
    cases m with
    | none => cases hw
    | some m =>
    obtain ⟨v, vm, us, -, -, -, h2⟩ := N.rec_commit hl hv
    exact (iss h2 fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩).elim
  | mma kd a o1 a1 aT b i ms sc en =>
    obtain ⟨x, ss, rs, ds, v, u, -, -, -, rfl⟩ := N.rec_mma hl hv
    exact (iss rfl fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩).elim
  | tcCp sh a o1 q =>
    obtain ⟨v, w, dc, ss, -, -, -, -, h3, -⟩ := N.rec_cp hl hv
    exact (iss h3 fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩).elim
  | tcLd sh pk ds a o1 hh0 =>
    cases pk with
    | true => cases hw
    | false =>
    obtain ⟨v, ls, u, r1, -, -, rfl, told, pick, so, ok, h1⟩ := N.rec_tcLd hl hv
    exfalso
    rcases List.mem_cons.1 hst0 with rfl | h2
    · simp at hb0
    · rcases meet_acc h1 (.inl ⟨st, h2, b0, hb0, hfp, by simp [hw0]⟩ : Holds r1 fp false) with h4 | ⟨_, h4, -⟩
      · rw [h4] at hm; exact absurd (List.mem_singleton.1 hm).symm (ns_far.1 _ _ _ _ _ _)
      · cases h4
  | stmatrix n tr a xs =>
    obtain ⟨v, ws, told, pick, rest, so, h0, h1, h2⟩ := N.rec_stm hl hv
    obtain ⟨st, hst, b, hb, hlb, hbw⟩ := mt h1
    exfalso
    rcases h2 with rfl | ⟨ls, h2, rfl⟩
    · cases hst
    · rw [List.mem_singleton.1 hst] at hb
      obtain ⟨⟨fp, y⟩, h3, h4⟩ := List.mem_map.1 hb
      cases h4; cases hbw
  | alloc a n =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨kk, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    obtain rfl := h.alloc_word t hla
    replace h1 := bind_iff.1 h1
    obtain ⟨x, hx, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ld, hld, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ss, hss, h1⟩ := h1
    obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
    have hand : ∀ p, (env k d t).pair = some p → NS p.hand := fun p hp => by
      obtain rfl := Option.some.inj ((h.pair_eq t).symm.trans hp); exact ns_far.2.2 _
    let Q : List (List (Ev Loc)) → Prop := fun l => ∀ st ∈ l, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → sm c o ∈ b.fp → b.fp = ld
    have two : ∀ {l1 l2 : List (List (Ev Loc))}, Q l1 → Q l2 → Q (l1 ++ l2) := fun h1 h2 st hst => (List.mem_append.1 hst).elim (h1 st) (h2 st)
    have one : ∀ {b0 : Access Loc Empty .thread}, (sm c o ∈ b0.fp → b0.fp = ld) → Q [[Ev.acc b0]] := fun h1 st hst b hb => by
      rw [List.mem_singleton.1 hst] at hb
      injection List.mem_singleton.1 hb with hb; subst hb; exact h1
    have hd : ∀ (f : Pair Loc → List (Ev Loc)), (∀ p, ∃ o, f p = [.acc ⟨[p.hand], o⟩]) → Q ((env k d t).pair.toList.map f) := fun f hf st hst b hb hl => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hst
      obtain ⟨o', ho⟩ := hf p
      rw [ho] at hb
      injection List.mem_singleton.1 hb with hb; subst hb
      exact absurd (List.mem_singleton.1 hl).symm (hand p (Option.mem_toList.1 hp) _ _)
    have far : ∀ {l0 : Loc}, NS l0 → sm c o ∈ [l0] → [l0] = ld := fun h1 h2 => absurd (List.mem_singleton.1 h2).symm (h1 _ _)
    have hrs : Q rs := by
      split at h2
      · split at h2
        · cases h2
          exact two (two (two (hd _ fun p => ⟨_, rfl⟩) (one fun _ => rfl)) (hd _ fun p => ⟨_, rfl⟩)) (one (far (ns_far.1 _ _ _ _)))
        · replace h2 := bind_iff.1 h2
          obtain ⟨_, -, h2⟩ := h2
          replace h2 := bind_iff.1 h2
          obtain ⟨cs, h4, h2⟩ := h2
          cases h2
          refine two (two (two (two (two (two (l1 := [_]) (l2 := [_]) (one ?_) (one ?_)) (hd _ fun p => ⟨_, rfl⟩)) (hd _ fun p => ⟨_, rfl⟩)) (one fun _ => rfl)) ?_) (one (far (ns_far.1 _ _ _ _)))
          · exact far (ns_far.2.1 _ _)
          · intro hl
            obtain ⟨cl, h5, h6⟩ := List.mem_flatten.1 hl
            obtain ⟨c', hc, h7⟩ := mapM_mem h4 _ h5
            replace h7 := bind_iff.1 h7
            obtain ⟨sp, h8, h7⟩ := h7
            exact absurd rfl (tms hss hc h8 h7 _ h6 _ _)
          · split
            · intro st hst; cases hst
            · exact hd _ fun p => ⟨_, rfl⟩
      · cases h2; intro st hst; cases hst
    obtain ⟨st, hst, b, hb, hlb, -⟩ := mt h1
    rcases List.mem_append.1 hst with hst | hst
    · have h3 := hrs st hst b hb hlb
      rw [h3] at hlb
      obtain ⟨j, h4, h5⟩ := mem_bytes hld hlb
      exact .inr (.inr ⟨_, _, x, j, rfl, hx, h4, h5⟩)
    · rw [List.mem_singleton.1 hst] at hb
      injection List.mem_singleton.1 hb with hb; subst hb
      exact absurd (List.mem_singleton.1 hlb).symm (ns_far.1 _ _ _ _ _ _)
  | dealloc a n =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vt, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vn, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨kk, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    obtain rfl := h.alloc_word t hla
    obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
    exfalso
    obtain ⟨st, hst, b, hb, hlb, -⟩ := mt h1
    rcases List.mem_append.1 hst with hst | hst
    · split at h2
      · replace h2 := bind_iff.1 h2
        obtain ⟨cs, h3, h2⟩ := h2
        cases h2
        rw [List.mem_singleton.1 hst] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
        rcases hb with rfl | rfl
        · exact ns_far.2.1 _ _ _ _ (List.mem_singleton.1 hlb).symm
        · obtain ⟨_, -, h4⟩ := mapM_mem h3 _ hlb; exact tmem_ns h4 _ _ rfl
      · cases h2; cases hst
    · unfold Env.peerWait at hst
      split at hst
      · rw [List.mem_singleton.1 hst] at hb
        injection List.mem_singleton.1 hb with hb; subst hb
        exact ns_far.2.1 _ _ _ _ (List.mem_singleton.1 hlb).symm
      · cases hst
  | prefetchMap a =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    rw [← h1] at hst0; cases hst0
  | st sem sp n a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst0] at hb0
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb0
    injection h6 with h6; subst h6; cases hw0
  | atom sem sp n o x a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst0] at hb0
    injection List.mem_singleton.1 hb0 with h3; subst h3; cases hw0
  | red sem sp n m o a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst0] at hb0
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb0
    injection h6 with h6; subst h6; cases hw0
  | mbInit a n =>
    obtain ⟨v, ls, vn, c, -, h1, -, -, rfl⟩ := N.rec_init hl hv
    rw [List.mem_singleton.1 hst0] at hb0
    injection List.mem_singleton.1 hb0 with h3; subst h3; cases hw0
  | arrive sem sp x a n tx =>
    obtain ⟨v, ls, vn, c, vt, u, -, h1, -, -, -, rfl⟩ := N.rec_arrive hl hv
    rw [List.mem_singleton.1 hst0] at hb0
    injection List.mem_singleton.1 hb0 with h3; subst h3; cases hw0
  | stAsync n a xs mb =>
    obtain ⟨v, q, ls, ys, lm, u, -, -, h1, -, h2, rfl⟩ := N.rec_async hl hv
    rw [List.mem_singleton.1 hst0] at hb0; simp at hb0
  | waitLoop o0 sc x a ph q body p0 pos hint => exact .inl ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  | ld sem sp n ds a => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
  | spin sem sp n x a body p pos =>
    exfalso
    simp only [decide_eq_true_eq] at hsp
    subst hsp
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨v, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ls, h2, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    rw [← h1] at hst0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst0
    have key : fp = ls := by
      rcases hst0 with rfl | rfl <;> (injection List.mem_singleton.1 hb0 with h3; subst h3; exact hfp.symm)
    subst key
    obtain ⟨j, -, h4⟩ := mem_bytes h2 hm
    exact h.global_ne t h4
  | barWarp => exfalso; obtain ⟨told, pick, h1⟩ := N.step_of hl hv; obtain ⟨_, h2, -⟩ := mt (barWarp_step h1); cases h2
  | tcWait => exfalso; obtain ⟨told, pick, h1⟩ := N.step_of hl hv; obtain ⟨_, h2, _, h3, -⟩ := mt h1; rw [List.mem_singleton.1 h2] at h3; simp at h3
  | shfl | vote | redux | elect =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    casesm* _ ∧ _, ∃ _, _ <;> (obtain ⟨_, h2, -⟩ := mt (by assumption); cases h2)
  | cluArrive | cluWait =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    obtain ⟨st, hst, b, hb, hlb, -⟩ := mt h1
    rw [List.mem_singleton.1 hst] at hb
    injection List.mem_singleton.1 hb with hb; subst hb
    have := List.mem_singleton.1 hlb; rw [sm_def] at this; cases this
  | setmaxnreg =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    cases hla
    obtain ⟨st, hst, b, hb, hlb, -⟩ := mt h1
    rw [List.mem_singleton.1 hst] at hb
    injection List.mem_singleton.1 hb with hb; subst hb
    have := List.mem_singleton.1 hlb; rw [sm_def] at this; cases this
  | bar b n f =>
    cases f with
    | arrive | red => cases hw
    | sync =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨id, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨⟨_, _, _⟩, -, h1⟩ := h1
    obtain ⟨st, hst, b, hb, hlb, -⟩ := mt h1
    have : b.fp = [Loc.bar t.1 id] := by
      simp only [barEvs] at hst
      rcases List.mem_append.1 hst with hst | hst
      · rw [List.mem_singleton.1 hst] at hb
        injection List.mem_singleton.1 hb with hb; subst hb; rfl
      · split at hst
        · rw [List.mem_singleton.1 hst] at hb
          injection List.mem_singleton.1 hb with hb; subst hb; rfl
        · cases hst
    rw [this] at hlb
    have := List.mem_singleton.1 hlb; rw [sm_def] at this; cases this
  | trap => obtain ⟨told, pick, h1⟩ := N.step_of hl hv; cases h1
  | alu | approx | unpack | policy | bra | mapa =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    have hr0 : r = ⟨[], []⟩ := by casesm* _ ∧ _, ∃ _, _ <;> (symm; assumption)
    rw [hr0] at hst0; cases hst0
  | fence | groupCommit | launchDependents | asyncWait | exit =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    rw [← h1] at hst0
    rw [List.mem_singleton.1 hst0] at hb0; cases List.mem_singleton.1 hb0
  | _ => cases hw
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.own_reads
