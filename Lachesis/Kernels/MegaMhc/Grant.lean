import Kernels.MegaMhc.Opening

/-! # The allocator of a block

Its word holds one allocator's state, whoever has written it: so what an allocation is granted lies within the 512 columns. -/

namespace Lachesis.MegaMhc
open Front Flow Exec Warp

set_option maxRecDepth 100000

private theorem alloc_lines : ((List.range 4188).all fun p => !isAlloc (line p).2 || Nat.beq p 53 || Nat.beq p 4183 && match (line p).2 with | .dealloc .. => true | _ => false) = true := by decide +kernel

/-- An access of the allocator's word that is an operation of it. -/
def Turns (l : Loc) (b : Access Loc Empty .thread) : Prop := ∃ u use v, b = ⟨[l], .rmw .weak u use v⟩ ∧ ((∃ x y, u = .alloc x y) ∨ ∃ x y z, u = .dealloc x y z)
/-- A record's accesses of the word are such, where `P`. -/
def Ally (l : Loc) (P : Prop) (r : StepOut Loc) : Prop := (∀ us ∈ r.unit, ∀ b ∈ us, l ∉ b.fp) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → l ∈ b.fp → Turns l b ∧ P

theorem Free.ally {l : Loc} {P : Prop} {r : StepOut Loc} (h : Free r l) : Ally l P r := ⟨h.1, fun st hs b hb hl => (h.2 st hs b hb hl).elim⟩
theorem Ally.fail {l : Loc} {P : Prop} {r : StepOut Loc} (h : Ally l P r) : Ally l P r.fail := by
  refine ⟨h.1, fun st' hs b hb => ?_⟩
  rcases List.mem_append.1 hs with hs | hs
  · exact h.2 st' hs b hb
  · rw [List.mem_singleton] at hs; subst hs; simp at hb

section
variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {r : StepOut Loc}
include h

omit h in
/-- A meeting's own accesses are elsewhere. -/
theorem meet_ally {i : Instr Nat} {x : Nat} {ok : Bool} {told : Lachesis.Told} {pick : Pick} {rest : List (List (Ev Loc))} {s0 : State} (hm : meetStep (env k t) s i x false told pick rest (some s0) ok = some (r, s')) {l : Loc} {P : Prop} (hl : ∀ m n, (env k t).meet m n ≠ l)
    (hr : ∀ st ∈ rest, ∀ b, Ev.acc b ∈ st → l ∈ b.fp → Turns l b ∧ P) : Ally l P r := by
  rcases meetStep_cases hm with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · refine ⟨by simp, fun st hs b hb hlb => ?_⟩
    rcases List.mem_append.1 hs with hs | hs
    · exfalso
      simp [syncEvs, meetEv] at hs
      rcases hs with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hlb <;> exact hl _ _ hlb.symm
    · exact hr st hs b hb hlb
  · simp [Ally, meetEv]

theorem dealloc_ally {a a1 : Src Nat} (ht : Took (env k t) s (.dealloc a a1) r s') (c : Nat) : Ally (k.own (.alloc c 1)) (t.1.val = c) r := by
  obtain ⟨told, pick, ht⟩ := ht
  simp only [Instr.step, h.alloc t, Env.peerWait, h.pair t, tcStep, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at ht
  obtain ⟨x, -, y, -, z, -, h1⟩ := ht
  simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, List.append_nil] at h1
  split at h1
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨_, ⟨cs, h3, rfl⟩, h2⟩ := h1
    refine meet_ally h2 (fun m n => by rw [env_meet]; simp) fun st hs b hb hl => ?_
    rw [List.mem_singleton] at hs; subst hs
    simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have h5 := List.mem_singleton.1 hl
      rw [h5]
      exact ⟨⟨_, _, _, rfl, .inr ⟨_, _, _, rfl⟩⟩, (Loc.alloc.inj (Prod.mk.inj h5).2).1.symm⟩
    · exfalso
      obtain ⟨v, -, h4⟩ := mapM_mem h3 _ hl
      have := no_locate (k := k) (t := t) h4
      simp [Realizable.Layout.Data, Realizable.Cell] at this
  · exact meet_ally h1 (fun m n => by rw [env_meet]; simp) fun st hs => by cases hs
end

/-- A block's allocator is its launch's own. -/
theorem touch_alloc {k : Job} {t : Thread k} {rd : Bool} {κ : Option Nat} {c n : Nat} (h : Touch t rd (κ, .alloc c n)) : κ = some k.κ.val := by
  generalize h3 : ((κ, .alloc c n) : Loc) = l at h
  cases h with
  | shared => exact (congrArg Prod.fst h3)
  | buffer => exact absurd (congrArg Prod.snd h3) (by simp [gl])
  | param => exact (congrArg Prod.fst h3)
  | word => exact (congrArg Prod.fst h3)

namespace Guide
variable {S : Launches} {X : Run S} (W : Guide X)

/-- **Whatever touches the word is an operation of the allocator**, of a thread of the block. -/
theorem alloc_ev (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {e : X.E} {κ : Fin S.launches.length} {c : Nat} (hl : X.H.In e ((some κ.val, .alloc c 1) : Loc)) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ u i j b, X.H.ev e = .own u (u, i) j (.acc b) ∧ Turns (some κ.val, .alloc c 1) b ∧ u.1 = κ ∧ u.2.1.val = c ∧ ((W.st u i).pc = 53 ∨ (W.st u i).pc = 4183) := by
  obtain ⟨name, -, -, hn, -⟩ := X.he
  have lone : (sid S).Lone ((some κ.val, .alloc c 1) : Loc) := Launches.lone nofun
  have ally : ∀ {u : Threads S} {n : Nat} {r : StepOut Loc}, X.Here u n → (X.all u)[n]? = some r → Ally (some u.1.val, .alloc c 1) (u.2.1.val = c ∧ ((W.st u n).pc = 53 ∨ (W.st u n).pc = 4183)) r := by
    intro u n r hh hr
    have hn := (W.tape u).next hr
    obtain ⟨⟨g, i0⟩, hc⟩ := next_line hn
    obtain ⟨hl, hf⟩ := (X.setup u.1).coded u.2 _ _ hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have hb := List.all_eq_true.1 alloc_lines (W.st u n).pc (List.mem_range.2 (by rw [(X.setup u.1).length] at hlt; unfold tlen at hlt; split at hlt <;> omega))
    rw [← hl] at hb
    cases hi : isAlloc i0 with
    | false => exact next_of (k := ⟨S, u.1⟩) (P := Ally _ _) ⟨by simp, by simp⟩ Ally.fail hc hn fun ht => (free_alloc (X.setup u.1) hi ht _ c 1).ally
    | true =>
      by_cases h53 : (W.st u n).pc = 53
      · have h0 : crossed (W.st u) n = 0 := by
          by_contra h0
          have := late_pc (X.setup u.1) (W.tape u) (List.getElem?_eq_some_iff.1 hr).1.le (Nat.pos_of_ne_zero h0)
          omega
        by_cases hne : r = ⟨[], []⟩
        · subst hne; exact ⟨by simp, by simp⟩
        obtain ⟨hlen, he⟩ := List.getElem?_eq_some_iff.1 hr
        obtain ⟨-, -, -, -, -, -, -, A⟩ := W.at_alloc hlen (W.early hT hlen.le hh h0) (by rw [he]; exact hne) h53
        rw [he] at A
        obtain ⟨-, ins, ⟨-, u1, v1, rest, rfl, rest', v, rfl, hg⟩ | ⟨-, rfl⟩⟩ := At.alloc (X.setup u.1) A (by decide) (by decide)
        · refine ⟨by simp, fun st hs b hb hl => ?_⟩
          simp only [met, List.cons_append, List.nil_append, List.mem_cons] at hs
          split at hg
          · obtain ⟨b1, l, m1, m2, m3, hs1, -, -, rfl⟩ := hg
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hb <;> subst hb
            · simp at hl
            · simp at hl
            · have h5 := List.mem_singleton.1 (show _ ∈ [_] from hl)
              rw [h5]; exact ⟨⟨_, _, _, rfl, .inl ⟨_, _, rfl⟩⟩, (Loc.alloc.inj (Prod.mk.inj h5).2).1.symm, .inl h53⟩
            · obtain ⟨q, j, h9⟩ := (X.setup u.1).span_cells hs1 _ hl
              exact absurd (congrArg Prod.snd h9) (by simp)
            · simp [sm] at hl
            · simp at hl
            · simp at hl
          · subst hg
            simp at hs
            rcases hs with rfl | rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl
        · exact ⟨by simp [missed], by simp [missed]⟩
      · rw [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq, or_iff_right h53, Bool.and_eq_true] at hb
        have hb' := Nat.eq_of_beq_eq_true hb.1
        replace hb := hb.2
        cases i0 <;> first | cases hb; done | skip
        exact next_of (k := ⟨S, u.1⟩) (P := Ally _ _) ⟨by simp, by simp⟩ Ally.fail hc hn fun ht =>
          let ⟨h1, h2⟩ := dealloc_ally (X.setup u.1) ht c
          ⟨h1, fun st hs b hb hl => ⟨(h2 st hs b hb hl).1, (h2 st hs b hb hl).2, .inr hb'⟩⟩
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | unit i0 b =>
    exfalso
    obtain ⟨u, n, v, j, r, b0, -, hr, h5, h6, h7⟩ := Prog.unit_name hn he
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
    unfold Exec.In at hl
    rw [fp_unit he, show b.fp = b0.fp from congrArg Access.fp h7] at hl
    replace hl := lone.mem.1 hl
    have h10 : ∃ x, X.H.ev i0 = .own u (u, n) 0 x := by
      have := hn i0
      rw [h6] at this
      simp only [Prog.evAt, Option.map_eq_some_iff] at this
      obtain ⟨x, -, h⟩ := this
      cases h11 : X.H.ev i0 <;> rw [h11] at h <;> cases h
      exact ⟨_, rfl⟩
    obtain ⟨x, h10⟩ := h10
    have hκ := (X.touches u hr).1 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) _ hl
    rw [touch_alloc hκ] at hl
    exact (ally (Run.here h10) hr).1 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) hl
  | own u q k x =>
    obtain ⟨n, j, rfl, -, h4⟩ := Prog.own_name hn he
    obtain ⟨r, hr, h5⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    cases x with
    | acc b =>
      unfold Exec.In at hl
      rw [fp_own he] at hl
      replace hl := lone.mem.1 hl
      have hκ := (X.touches u hr).2 st (List.mem_of_getElem? h6) b (List.mem_of_getElem? h7) _ hl
      have hκ := touch_alloc hκ
      rw [hκ] at hl ⊢
      obtain ⟨h8, h9⟩ := (ally (Run.here he) hr).2 st (List.mem_of_getElem? h6) b (List.mem_of_getElem? h7) hl
      exact ⟨u, n, k, b, rfl, h8, Fin.ext (Option.some.inj hκ).symm, h9⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm

theorem alloc_fp (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {w : X.E} {κ : Fin S.launches.length} {c : Nat} (h1 : X.H.IsMemOp w) (h2 : X.H.In w ((some κ.val, .alloc c 1) : Loc)) : X.H.fp w = [((some κ.val, .alloc c 1) : Loc)] := by
  have lone : (sid S).Lone ((some κ.val, .alloc c 1) : Loc) := Launches.lone nofun
  by_cases hi : X.H.IsInit w
  · obtain ⟨l', v, he⟩ := hi
    have h3 : X.H.fp w = [l'] := by simp [Exec.fp, he]
    unfold Exec.In at h2
    rw [h3] at h2 ⊢
    rw [List.mem_singleton.1 h2]
  · obtain ⟨u, i, j, b, he, ⟨up, use, v, rfl, -⟩, -⟩ := W.alloc_ev hT h2 hi h1
    rw [fp_own he]; simp [Ev.fp, lone.byte]

theorem alloc_rv (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {a w : X.E} {κ : Fin S.launches.length} {c : Nat} (hrf : X.H.rf w ((some κ.val, .alloc c 1) : Loc) a) {s : TmemState} (hs : X.H.wv w = .tmem [s]) : X.H.rv a = .tmem [s] := by
  obtain ⟨h1, h2, h3, h4⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have ha := W.alloc_fp hT (.inl h2) h4
  have hw := W.alloc_fp hT (.inr h1) h3
  rw [← hs]
  refine X.ha.rv_eq h2 (w := w) (fun l' h => ?_) (hw.trans ha.symm) (.inl ⟨by rw [hs]; rfl, by rw [ha]; simp⟩)
  unfold Exec.In at h
  rw [ha] at h
  rw [List.mem_singleton.1 h]; exact hrf

/-- **The word's value is one allocator's state**, whatever is written there. -/
theorem alloc_val (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {e : X.E} {κ : Fin S.launches.length} {c : Nat} (hl : X.H.In e ((some κ.val, .alloc c 1) : Loc)) (hw : X.H.Writes e) :
    ∃ s, X.H.wv e = .tmem [s] := by
  classical
  let l : Loc := (some κ.val, .alloc c 1)
  have lone : (sid S).Lone l := Launches.lone nofun
  have fin : {a | ¬X.H.IsInit a ∧ X.H.Writes a ∧ X.H.In a l}.Finite := X.he.finite_own fun a ⟨h1, h2, h3⟩ => by
    obtain ⟨u, i, j, b, h, -⟩ := W.alloc_ev hT h3 h1 (.inr h2); exact ⟨_, _, _, _, h⟩
  let A := fin.toFinset
  have hA : ∀ {a}, a ∈ A ↔ ¬X.H.IsInit a ∧ X.H.Writes a ∧ X.H.In a l := by simp [A]
  have init : ∀ {w}, X.H.IsInit w → X.H.In w l → ∃ s, X.H.wv w = .tmem [s] := by
    rintro w ⟨l', v, he⟩ hl
    unfold Exec.In at hl
    rw [show X.H.fp w = [l'] by simp [Exec.fp, he], List.mem_singleton] at hl
    subst hl
    rw [show X.H.wv w = v by simp [Exec.wv, he], X.he.initial_value he]
    refine ⟨TmemState.init, ?_⟩
    change ((some κ.val).bind (S.launches[·]?)).elim Val.leftover (fun g => g.ℓ.init g.d (.alloc c 1)) = _
    rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
  by_cases hi : X.H.IsInit e
  · exact init hi hl
  have go : ∀ m, ∀ a ∈ A, (A.filter (X.H.co · a)).card = m → ∃ s, X.H.wv a = .tmem [s] := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro a ha hm
    obtain ⟨h1, h2, h3⟩ := hA.1 ha
    obtain ⟨u, i, j, b, he, ⟨up, use, v, rfl, hup⟩, -⟩ := W.alloc_ev hT h3 h1 (.inr h2)
    have hr : X.H.Reads a := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
    obtain ⟨w, hrf⟩ := X.ha.wf.rf_total a l hr h3
    obtain ⟨hww, -, hwl, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
    have hco := (X.ha.rmw_source hrf h2).1
    have src : ∃ s, X.H.wv w = .tmem [s] := by
      by_cases hiw : X.H.IsInit w
      · exact init hiw hwl
      · refine ih _ ?_ w (hA.2 ⟨hiw, hww, hwl⟩) rfl
        rw [← hm]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
        · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨h4, X.ha.wf.co_trans _ _ _ h5 hco ⟨l, (hA.1 h4).2.2, h3⟩⟩
        · exact X.ha.wf.co_irrefl w (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hA.2 ⟨hiw, hww, hwl⟩, hco⟩))).2
    obtain ⟨s, hs⟩ := src
    have hv : v = .tmem [s] := by
      have := W.alloc_rv hT hrf hs
      simpa [Exec.rv, Exec.acc?, he, Op.rv?] using this
    have hw : X.H.wv a = (up.eval v).getD v := by simp [Exec.wv, he, Exec.acc?]
    rw [hw, hv]
    rcases hup with ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩
    · simp only [Upd.eval]; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · simp only [Upd.eval]; split
      · rcases x with _ | x
        · exact ⟨_, rfl⟩
        · exact ⟨s, by simp⟩
      · exact ⟨_, rfl⟩
  exact go _ e (hA.2 ⟨hi, hw, hl⟩) rfl
/-- **A grant lies within the 512 columns.** -/
theorem in_room (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {e : X.E} {u : Threads S} {r : Threads S × Nat} {j b : Nat} {m : Val}
    (he : X.H.ev e = .own u r j (.acc ⟨[((some u.1.val, .alloc u.2.1.val 1) : Loc)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m⟩)) (hf : (Cond.room 8).eval m = some true → m.fits b 8 = true) : b + 8 ≤ 16 := by
  have lone : (sid S).Lone ((some u.1.val, .alloc u.2.1.val 1) : Loc) := Launches.lone nofun
  have hl : X.H.In e ((some u.1.val, .alloc u.2.1.val 1) : Loc) := by unfold Exec.In; rw [fp_own he]; simp [Ev.fp, lone.byte]
  obtain ⟨w, hrf⟩ := X.ha.wf.rf_total e _ (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) hl
  obtain ⟨hww, -, hwl, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨s, hs⟩ := W.alloc_val hT hwl hww
  have hv : m = .tmem [s] := by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using W.alloc_rv hT hrf hs
  have h1 := X.ha.blocks_answers he rfl
  have h2 := hf (by simpa [Op.answers] using h1)
  rw [hv] at h2
  simp only [Val.fits, List.all_cons, List.all_nil, Bool.and_true, TmemState.fits, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1.2
end Guide
end Lachesis.MegaMhc
