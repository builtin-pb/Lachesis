import Kernels.FA4Causal.Clc

/-! # All that a thread hears is right

The handle of Tensor Memory is read behind barrier 2, and only its allocation writes it. Then, time after time, nothing wrong counts: the meetings (`meets_right`), the answers (`told_right`), the handle.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i i' j j' k' m n c w N p : Nat} {r r' : Rec} {x : Item} {e e' a a' s : E} {y : Ev Loc} {b : Bool}
include V L

open Classical in
/-- What a block does at barrier 2. -/
theorem uses2 (hC : Clean runs P Q H F' c N) (hN : 1 ≤ N) : Uses H runs c 2 416 416 := by
  have key {t : Thread k} {i i' : Nat} {r r' : Rec} (hc : t.1.val = c) (hr : (runs t)[i]? = some r) (hle : i ≤ i') (hr' : (runs t)[i']? = some r') (he : ∃ e k' y, H.ev e = .own t (t, i') k' y ∧ Real r' y) (hq : ¬Quiet r') : (∀ u ∈ r.unit, ∀ a ∈ u, .bar t.1 2 ∉ a.fp) ∧ (AtBar t.1 2 r → t.2.val < 416 ∧ ∃ w, Crosses t.1 2 416 416 w r ∧ (w = false → ∀ (i₁ : Nat) (r₁ : Rec), i < i₁ → ((runs t).take (i' + 1))[i₁]? = some r₁ → ¬AtBar t.1 2 r₁)) := by
    obtain ⟨e, k', y, hev, hy⟩ := he
    exact crossings V.set (later_take (V.later t) (i' + 1)) (begun V L hC hN hc hr' hev hy hq) (i := i) (r := r) (by rw [List.getElem?_take_of_lt (by omega)]; exact hr)
  refine ⟨by decide, fun t i r hc hr he u hu a ha _ => ?_, fun t i r hc hr he hA => ?_⟩
  · have := (key hc hr le_rfl hr he fun h => by rw [h.1] at hu; cases hu).1 u hu a ha
    rwa [hc] at this
  · subst hc
    obtain ⟨hn, w, hw, -⟩ := (key rfl hr le_rfl hr he fun h => h.no_bar hA).2 hA
    refine ⟨hn, decide (Crosses t.1 2 416 416 true r), ?_, fun hf i' r' hlt hr' he' hA' => ?_⟩
    · by_cases h : Crosses t.1 2 416 416 true r
      · rw [decide_eq_true h]; exact h
      · rw [decide_eq_false h]; cases w <;> [exact hw; exact (h hw).elim]
    · have hf := of_decide_eq_false hf
      obtain ⟨-, w', hw', hl⟩ := (key rfl hr hlt.le hr' he' fun h => h.no_bar hA').2 hA
      cases w' with
      | true => exact hf hw'
      | false => exact hl rfl i' r' hlt (by rw [List.getElem?_take_of_lt (by omega)]; exact hr') hA'

/-- **The handle is heard rightly.** -/
theorem handle_right {rs : List Rec} {F'' : List Item} (hC : Clean runs P Q H F' c 1) (hc : t.1.val = c) (hQ : Q t = r :: rs) (hF : F' t = x :: F'') (ho : ¬Ok k t x r) (hx : x.act = .handle) : ¬Counts runs H t (P t).length x r := by
  intro hcnt
  obtain ⟨hr0, hrun⟩ := stop_rec V L hQ
  have hE := (L t).ends
  rw [hQ, hF] at hE
  obtain ⟨hU, hp⟩ := upto V L (u := t) (j := (P t).length) le_rfl
  rw [List.drop_eq_nil_of_le (L t).path.split.2.le, List.filterMap_nil, List.nil_append, hF] at hp
  subst hc
  have hd : Did k q t.1 (wp t) (ln t) x.m .handle r := by
    cases hE with
    | untold h o =>
      exfalso
      rcases hcnt with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1 fun st hst o ins hm => by
          obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
          · rw [h] at hst; cases hst
          · rw [h, List.mem_singleton] at hst; subst hst; exact (hq _ hm).elim
      · refine o fun st hst fp v hm hfix a hi => ?_
        obtain ⟨-, h | ⟨st', h, hq⟩⟩ := h
        · rw [h] at hst; cases hst
        · rw [h, List.mem_singleton] at hst; subst hst
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          obtain ⟨e, he⟩ := h1 j _ (by rw [h]; exact hj)
          exact V.heard he hfix hi
    | wrong hx' _ _ =>
      unfold Looks at hx'
      rw [hx] at hx'
      cases hx' with
      | plain _ h => exact h
      | bad h | met h | tcBad h | tc h => cases h
  cases hd with
  | @handle v =>
  rcases hcnt with ⟨h1, -⟩ | ⟨-, h1⟩
  · refine h1 fun st hst o ins hm => ?_
    rw [List.mem_singleton.1 hst] at hm; simp at hm
  obtain ⟨e, he⟩ := h1 0 _ rfl
  refine ho ⟨fun st hst o ins hm => ?_, ?_⟩
  · rw [List.mem_singleton.1 hst] at hm; simp at hm
  rw [hx]
  -- its place, and the barrier before it
  have hxm : x ∈ plan q runs t := by rw [hp]; simp
  have hwx : wp t = 12 ∧ x.t = 0 ∧ x.j = 30 ∧ x.s = 2 := by
    have h2 := entry_mem hxm
    unfold prog at h2
    rcases List.mem_append.1 h2 with h2 | h2
    · rcases List.mem_append.1 h2 with h2 | h2
      · obtain ⟨h3, -, -, -, h4⟩ := (before_ok (W := world runs t.1) (w := wp t) (l := ln t)).2 _ h2
        obtain ⟨h5, h6, h7⟩ := h4 hx; exact ⟨h5, h3, h6, h7⟩
      · exact (run_no_handle (V.set.wp_lt t) h2 hx).elim
    · exact (((span_fin (V.set.wp_lt t)).2 _ h2).2.2 (.inr (.inr hx))).elim
  obtain ⟨hw, hxt, hxj, hxs⟩ := hwx
  have mem12 {u : Thread k} (hw : wp u = 12) {y : Entry} (h : y ∈ start12) : ∃ m, (⟨y, m⟩ : Item) ∈ plan q runs u := by
    refine item_mem (List.mem_append_left _ (List.mem_append_left _ ?_)) 0
    unfold before
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
    exact List.mem_append_right _ h
  obtain ⟨mb', hmb⟩ := mem12 hw (y := ⟨0, 30, 1, .bar 747 2 416 true⟩) (.tail _ (.head _))
  obtain ⟨ib, rb, hlb, hrb, hdb⟩ := hU.done _ (mem_before V.set hp hmb (by unfold Entry.lt; simp only; omega))
  unfold Is at hdb
  obtain ⟨ub, vb, h2, h3⟩ : ∃ u v, rb.own[2]? = some [arrEv t.1 2 416 416 u] ∧ rb.own[3]? = some [waitEv t.1 2 u v] := by cases hdb; exact ⟨_, _, rfl, rfl⟩
  obtain ⟨qb, hqb⟩ := V.back he (i' := ib) (k'' := 3) (j := 0) (.inl hlb) (z := waitEv t.1 2 ub vb) (by simp [ownAt, hrb, h3])
  -- the lane that allocates
  let u : Thread k := (t.1, ⟨384, by have := V.set.nthreads; omega⟩)
  have hwu : wp u = 12 := show 384 / 32 = 12 by decide
  have hlu : ln u = 0 := show 384 % 32 = 0 by decide
  obtain ⟨ia, ja, ra, ua, a, hra, hA, -, ha, -, hpath⟩ := V.gate (uses2 V L hC le_rfl) (t := t) rfl hrb h2 hqb (t' := u) rfl (show 384 < 416 by decide)
  obtain ⟨ma, hma⟩ := mem12 hwu (y := ⟨0, 30, 0, .alloc 746⟩) (.head _)
  obtain ⟨i1, r1, hl1, hr1, hd1⟩ : ∃ (i1 : Nat) (r1 : Rec), i1 < ia ∧ (runs u)[i1]? = some r1 ∧ Is k q u ⟨⟨0, 30, 0, .alloc 746⟩, ma⟩ r1 := by
    rcases where_ V L (u := u) hC rfl hra ha (.inl ⟨⟨[.bar t.1 2], _⟩, rfl, _, .head _, by simp⟩) with h | ⟨G, y, F, h4, h5, hU', -⟩ | ⟨G, y, F, h4, h5, h6, hU', -⟩
    · exact (h.no_bar hA).elim
    · refine hU'.done _ (mem_before V.set h4 hma ?_)
      obtain ⟨s, n', w', hy⟩ := h5.at_bar hA
      have hs := (seldom (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (V.set.wp_lt u)).all _ (entry_mem (show y ∈ plan q runs u by rw [h4]; simp))
      unfold Seldom at hs; rw [hy] at hs
      have := (hs.2 rfl).2
      unfold Entry.lt; simp only; omega
    · obtain ⟨i1, r1, h7, h8⟩ := hU'.done _ (mem_before V.set h4 hma (by
        unfold clock at h5; unfold Entry.lt; simp only
        split at h5
        · split at h5 <;> omega
        · omega))
      exact ⟨i1, r1, by omega, h8⟩
  unfold Is at hd1
  obtain ⟨b1, h4, hb1⟩ : ∃ b1, r1.own[4]? = some [.acc ⟨by_ u.1 handleAt 4, .write .weak (32 * b1)⟩] ∧ 32 * b1 % 2 ^ 32 = 0 := by
    cases hd1 with
    | allocLane h => exact (h hlu).elim
    | allocLead _ hb => exact ⟨_, rfl, hb⟩
  obtain ⟨wv, hwv⟩ := V.back ha (i' := i1) (k'' := 4) (j := 0) (.inl hl1) (z := .acc ⟨by_ u.1 handleAt 4, .write .weak (32 * b1)⟩) (by simp [ownAt, hr1, h4])
  have hCe : H.Cause wv e := V.ha.base_cause (((V.path hwv ha (.inl hl1) (by simp [tcgen05, hwv]) (by simp [tcgen05, ha, arrEv])).trans hpath).trans (V.path hqb he (.inl hlb) (by simp [tcgen05, hqb, waitEv]) (by simp [tcgen05, he])))
    (proxy_own hwv (by simp)) (proxy_own he (by simp))
  have hne : wv ≠ e := by rintro rfl; rw [hwv] at he; simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq] at he; exact nomatch he.2.2.2.2
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id V.he
  have h9 := load_num V.ha (e := e) (fp := by_ t.1 handleAt 4) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) (by simp [Exec.fp, he, Ev.fp]) 0 (fun w l i hrf hl => ?_) fun l hl => by
    obtain ⟨p, rfl, -⟩ := mem_by.1 hl
    rw [show H.space (sm t.1 p) = .shared by rw [hsp, sm_eq]; rfl]; rfl
  · obtain ⟨x', hx', hxy⟩ := h9
    rw [show H.rv e = v by simp [Exec.rv, Exec.acc?, he, Op.rv?]] at hx'
    rw [show (by_ t.1 handleAt 4).length = 4 by simp [by_]] at hxy
    intro st hst fp v' hm
    rw [List.mem_singleton.1 hst] at hm; cases List.mem_singleton.1 hm
    exact ⟨x', hx', by simpa using hxy⟩
  · obtain ⟨hi, rfl⟩ := by_at.1 hl
    obtain ⟨hww, -, hwl, -⟩ := V.ha.wf.rf_wf _ _ _ hrf
    have hwvl : H.In wv (sm t.1 (handleAt + i)) := by
      rw [Exec.In, show H.fp wv = by_ t.1 handleAt 4 by simp [Exec.fp, hwv, Ev.fp]; rfl]; exact mem_by.2 ⟨_, rfl, by omega, by omega⟩
    have hwi : ¬H.IsInit w := fun hi => V.ha.no_read_init hrf hi (by simp [Exec.Writes, Exec.acc?, hwv, Op.writes]) hwvl (not_init_own hwv) hne hCe
    -- only an allocation writes there
    obtain ⟨b2, hw2, hb2⟩ : ∃ b2, H.wv w = .num (32 * b2) ∧ H.fp w = by_ t.1 handleAt 4 ∧ 32 * b2 % 2 ^ 32 = 0 := by
      cases hev : H.ev w with
      | init l v => exact (hwi ⟨_, _, hev⟩).elim
      | own t2 rr k' y =>
        obtain ⟨i2, r2, rfl, hr2, j2, hj2⟩ := V.of_own hev
        cases y with
        | acc a2 =>
          obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hj2
          have m1 := List.mem_of_getElem? h5
          have m2 := List.mem_of_getElem? h6
          have hl2 : sm t.1 (handleAt + i) ∈ a2.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hwl
          have hc2 : t2.1.val = t.1.val := (((V.home_rec hr2).1 st m1 a2 m2 _ hl2).1 _ _ _ _ (sm_eq _ _)).symm
          have hw2 : a2.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hww
          have hq2 : ¬Quiet r2 := by
            rintro ⟨-, h | ⟨st', h, hq⟩⟩
            · rw [h] at m1; cases m1
            · rw [h, List.mem_singleton] at m1; subst m1
              have := hq _ m2
              obtain ⟨fp, op⟩ := a2
              unfold QuietEv at this; split at this
              · rename_i e; cases e; cases hw2
              · rename_i e; cases e
              · exact this
          have hB := begun V L hC le_rfl hc2 hr2 hev (.inl ⟨a2, rfl, _, hl2, by simp [sm_eq]⟩) hq2
          obtain ⟨b, hb, hb'⟩ := (handles V.set (later_take (V.later t2) (i2 + 1)) hB (i := i2) (by rw [List.getElem?_take_of_lt (by omega)]; exact hr2)).1 st m1 a2 m2 hw2 (handleAt + i) (by omega) (by omega) (by rw [hc2]; exact hl2)
          subst hb
          exact ⟨b, by simp [Exec.wv, hev, Exec.acc?], by simp [Exec.fp, hev, Ev.fp, hc2], hb'⟩
        | _ => simp [Exec.Writes, Exec.acc?, hev] at hww
      | unit i0 a2 =>
        exfalso
        obtain ⟨t2, i2, n, j2, r2, y2, b0, h0, hr2, -, hb, hfp, -, -, -, hwr, -⟩ := V.of_unit hev
        obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 hb
        have m1 := List.mem_of_getElem? h5
        have m2 := List.mem_of_getElem? h6
        have hl2 : sm t.1 (handleAt + i) ∈ b0.fp := by rw [← hfp]; simpa [Exec.In, Exec.fp, hev] using hwl
        have hc2 : t2.1.val = t.1.val := (((V.home_rec hr2).2 st m1 b0 m2 _ hl2).1 _ _ _ _ (sm_eq _ _)).symm
        have hw2 : b0.op.writes = true := by rw [← hwr]; simpa [Exec.Writes, Exec.acc?, hev] using hww
        have hB := begun V L hC le_rfl hc2 hr2 h0 (.inr ⟨st, m1, b0, m2, _, hl2, by simp [sm_eq]⟩) (fun h => by rw [h.1] at m1; cases m1)
        exact (handles V.set (later_take (V.later t2) (i2 + 1)) hB (i := i2) (by rw [List.getElem?_take_of_lt (by omega)]; exact hr2)).2 st m1 b0 m2 hw2 (handleAt + i) (by omega) (by omega) (by rw [hc2]; exact hl2)
    refine ⟨i, _, hw2, by rw [hb2.1, by_at]; exact ⟨hi, rfl⟩, ?_⟩
    have hb2 := hb2.2
    generalize 32 * b2 = n at hb2
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num <;> omega

/-- **Nothing wrong counts**: what a thread hears that has an event after it is as the plan has it. -/
theorem truth (N : Nat) : ∀ c, Clean runs P Q H F' c N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c u x r rs F'' hc hQ hF ho hN
  have hC := ih _ hN c
  by_cases hT : Tells x.act
  · rcases hT with ⟨n, hx⟩ | hx
    · exact told_right V L hC hc hQ hF ho hx rfl
    · have h1 : clock (wp u) x.toEntry = 1 := by
        have hp : plan q runs u = (ts u).filterMap id ++ x :: F'' := by rw [← hF]; exact (L u).path.split.1
        have h2 := entry_mem (show x ∈ plan q runs u by rw [hp]; simp)
        unfold prog at h2
        rcases List.mem_append.1 h2 with h2 | h2
        · rcases List.mem_append.1 h2 with h2 | h2
          · obtain ⟨h3, -, -, -, h4⟩ := (before_ok (W := world runs u.1) (w := wp u) (l := ln u)).2 _ h2
            obtain ⟨h5, h6, h7⟩ := h4 hx
            unfold clock; rw [ite_eq_left h3, ite_eq_left ⟨h5, h6⟩, h7]
          · exact (run_no_handle (V.set.wp_lt u) h2 hx).elim
        · exact (((span_fin (V.set.wp_lt u)).2 _ h2).2.2 (.inr (.inr hx))).elim
      rw [h1] at hC
      exact handle_right V L hC hc hQ hF ho hx
  · exact meets_right V L hC _ u x r rs F'' hc hQ hF ho hT rfl rfl
end
end Lachesis.FA4Causal
