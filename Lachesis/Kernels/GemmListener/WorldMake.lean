import Kernels.GemmListener.BuildSame

/-! # A `View` of any execution, and what common answers make of it

`View` of a whole execution and of the done part of a stall; and, with one `ans` for all threads of a cluster, each record that is an entry's is made as it says, and each other is of no matter.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type}

theorem run_issues {e : Env Reg Loc} : ∀ {rs : List Rec} {s z : State}, Run e s rs z → Issues e s rs z
  | [], _, _, h => h
  | _ :: _, _, _, ⟨y, h, h'⟩ => ⟨y, .inl h, run_issues h'⟩

theorem View.whole (h : Setup k d) (h0 : ∀ t, st t 0 = (env k d t).start) (h1 : ∀ t, Along k d t (runs t) (st t)) (hm : (k.prog d).Met runs) (hs : (k.prog d).Scheduled runs) {G : Exec (ids (Thread k) Nat Nat Loc) E}
    (he : (k.prog d).Executes runs G) (ha : G.Admitted) : View k d runs st G where
  set := h
  start := h0
  run := h1
  met := hm
  sched := hs
  he := he.upTo
  ha := ha
  back := by intro _ _ _ _ _ _ _ _ _ _ _ h; exact he.own_event h
  beside := by intro _ _ _ _ _ _ _ _ h _; exact he.own_event h
  units := fun _ hr hy hb => by
    obtain ⟨e, i, b, h1, h2, h3⟩ := he.unit_event hr hb (x := _) (by simp only [ownAt, hr, Option.bind_some]; exact hy)
    exact ⟨e, i, b, h1, h2, h3⟩
  all := .inr fun h => he.own_event h

/-- The done part of a stall. -/
theorem View.stall (h : Setup k d) (h0 : ∀ t, st t 0 = (env k d t).start) (h1 : ∀ t, Along k d t (runs t) (st t)) (hR : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (hm : (k.prog d).Met runs) (hs : (k.prog d).Scheduled runs) {G : Exec (ids (Thread k) Nat Nat Loc) E}
    (he : (k.prog d).Executes runs G) {D : E → Prop} (hh : G.HangAt D) (hf : ∀ e t r j, D e → G.ev e ≠ .own t r j .fail) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (ha : H.Admitted) : View k d runs st H := by
  have back {e : {e // D e}} {t : Thread k} {i j : Nat} {y : Ev Loc} (hev : H.ev e = .own t (t, i) j y) {i' j' n : Nat} {z : Ev Loc} (hlt : i' < i ∨ i' = i ∧ j' < j) (hz : ownAt runs t i' j' n = some z) : ∃ e', H.ev e' = .own t (t, i') j' z := by
    obtain ⟨e', he'⟩ := he.own_event hz
    exact ⟨⟨e', he.before hh _ _ e.2 (he.upTo.order he' (hp.own_iff.1 hev) hlt)⟩, hp.own_iff.2 he'⟩
  -- an event beside a done one, and no wait
  have near {e : {e // D e}} {t : Thread k} {i j : Nat} {y : Ev Loc} (hev : H.ev e = .own t (t, i) j y) {e' : E} {z : Ev Loc} (he' : G.ev e' = .own t (t, i) j z) (hb : G.blocks e' = false) : D e' := by
    by_contra hn
    obtain ⟨b, hw, rfl | hpo⟩ := hh.held e' ⟨_, _, _, _, he'⟩ hn
    · rw [hw.2.1] at hb; cases hb
    · obtain ⟨u, r, r', j1, j2, y1, y2, h1, h2, h3⟩ := hpo
      rw [he'] at h2; cases h2
      exact hw.1 (he.before hh _ _ e.2 ⟨_, _, _, _, _, _, _, h1, hp.own_iff.1 hev, h3⟩)
  refine ⟨h, h0, h1, hm, hs, he.performs (he.before hh) hp, ha, back, fun {e t i j y} hev {n z} hz hb => ?_, fun {i0 t i u n r y b} hev hr hy hb => ?_, .inl fun e t r j h => hf e.1 t r j e.2 (hp.own_iff.1 h)⟩
  · obtain ⟨e', he'⟩ := he.own_event hz
    refine ⟨⟨e', near hev he' ?_⟩, hp.own_iff.2 he'⟩
    cases z with
    | acc b => 
      have := hb b rfl
      obtain ⟨fp, op⟩ := b
      cases op with
      | read s u v => cases u <;> simpa [Exec.blocks, acc?, he', Op.mapR, Op.blocks] using this
      | rmw s u b v => rcases b with _ | b <;> [skip; cases b] <;> simpa [Exec.blocks, acc?, he', Op.mapR, Op.blocks] using this
      | _ => simp [Exec.blocks, acc?, he', Op.mapR, Op.blocks]
    | _ => simp [Exec.blocks, acc?, he']
  · obtain ⟨e', i', b', h2, h3, name', h4⟩ := he.unit_event hr hb (x := y) (by simp only [ownAt, hr, Option.bind_some]; exact hy)
    -- a unit's issue is no wait
    obtain ⟨o, rfl⟩ : ∃ o, y = .issue o := by
      obtain ⟨us, hus, -⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨c, rest, hc⟩ := (hR t).choose_spec.issueAlone r (List.mem_of_getElem? hr) (List.ne_nil_of_mem (List.mem_of_getElem? hus))
      rw [hc] at hy
      simp [(List.getElem?_eq_some_iff.1 hus).1] at hy
      exact ⟨c, hy.symm⟩
    have hi : D i' := near hev h3 (by simp [Exec.blocks, acc?, h3])
    have hd : D e' := hh.2.2.1 e' i' hi (by simp [issueOf, h2])
    have hg := hp.1 ⟨e', hd⟩
    rw [h2] at hg
    cases hv : H.ev ⟨e', hd⟩ with
    | init | own => rw [hv] at hg; cases hg
    | unit i1 b1 =>
      rw [hv] at hg
      simp only [Event.mapE, Event.unit.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine ⟨_, i1, b1, hv, hp.own_iff.2 h3, fun e => name' e.1, ?_⟩
      rw [← h4]
      obtain ⟨fp, op⟩ := b1
      cases op <;> rfl

/-! ## Records -/

section
variable {c w l p m m' : Nat} {x : Act} {q q' : St} {r : Rec}

/-- Only a meeting fails. -/
theorem Did.fine (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) (hs : x.isMeet = false) : r.fails = false := by
  cases h
  case bad => simp_all
  case badLd => cases hs
  case loose => exact absurd h0 ‹_›
  case cols | put | load | ask | commit => simp [StepOut.fails]
  all_goals first | (cases hs; done) | simp [StepOut.fails]

/-- A wait is never the first of a record. -/
theorem Did.first (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) {j n : Nat} {b : Access Loc Empty .thread} (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) (hw : b.op.blocks = true) : 0 < j ∧ ∃ z, (r.own[0]?).bind (·[0]?) = some z := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exfalso
    cases h
    case loose => exact absurd h0 ‹_›
    case cols | put =>
      obtain ⟨y, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hb); cases e; cases hw
    case load | ask | commit => have := List.mem_of_getElem? hb; simp at this
    all_goals (rcases n with _ | _ | n <;> simp [met] at hb <;> subst hb <;> cases hw)
  · refine ⟨hj, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    cases h
    case loose => exact absurd h0 ‹_›
    case cols | put | load | ask | commit | mma => simp at hb
    all_goals first | exact ⟨_, rfl⟩ | (simp at hb)

/-- The record of a request is a request's. -/
theorem Did.asks (h : Did k d c w l p m x q r m' q') {j n v : Nat} (hz : (r.own[j]?).bind (·[n]?) = some (.issue (.tryCancel v))) : j = 0 ∧ ∃ s, x = .ask s := by
  have mem : Ev.issue (.tryCancel v) ∈ r.own.flatten := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    exact List.mem_flatten.2 ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  cases h
  case ask s _ _ => 
    rcases j with _ | j
    · exact ⟨rfl, _, rfl⟩
    · simp at hz
  case loose =>
    have hL := ‹Loose k _ _ _ _›
    exfalso
    obtain ⟨st, h1, h2⟩ := List.mem_flatten.1 mem
    rcases hL.1 st h1 _ h2 with ⟨_, e, -⟩ | ⟨_, _, e⟩ | e | e | ⟨_, _, _, e⟩ <;> cases e
  case allocEven blk _ _ _ => cases blk <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at mem
  case relinquish blk => cases blk <;> by_cases hl : l = 0 <;> simp [met, hl] at mem
  case dealloc blk _ => cases blk <;> by_cases hl : l = 0 <;> simp [met, hl] at mem
  all_goals simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at mem
end

/-! ## Squares -/

section
variable {c w l W V : Nat} {a : Nat → Nat} {x : Entry}

/-- What a place reckoned from a square is used for is in a square that the thread makes. -/
theorem glob_lt (hx : x ∈ acts k c w l W a V) (h : x.act.glob = true) (hv : 0 < x.v) : x.v - 1 < V := by
  rcases parts hx with h1 | h1 | ⟨v, hv, h1⟩ | h1
  · have := ((run_opening k c w l W).at h1).2.1; unfold Spot.le at this; simp only at this; omega
  · have := ((run_before k c w).at h1).2.1; unfold Spot.le at this; simp only at this; omega
  · have h2 := (run_visit k c w l W a v).at h1
    have h3 := h2.1; have h4 := h2.2.1; unfold Spot.le at h3 h4; simp only at h3 h4; omega
  · exfalso
    have : ∀ x ∈ closing k c w V, x.act.glob = false := by
      unfold closing
      dsimp only
      split
      · simp [Act.glob]
      split
      · simp [Act.glob]
      split
      · split <;> simp [Act.glob, or_imp, forall_and]
      · simp
    rw [this x h1] at h; cases h
end
end Lachesis.GemmListener
