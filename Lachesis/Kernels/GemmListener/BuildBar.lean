import Kernels.GemmListener.BuildRound

/-! # The warps' meetings order memory, and so does the block's barrier 6 -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {S : Nat → Nat → Prop} {t u : Thread k} {i i' j n m L c : Nat} {x y : Entry} {r : Rec} {e e' b : E} {z : Ev Loc}

theorem came_eq (h : T.Came t i x) (h' : T.Came t i y) : x = y := by
  rcases h with h | ⟨h, F, _, _, _, _, h1, -⟩ <;> rcases h' with h' | ⟨h', F', _, _, _, _, h1', -⟩
  · rw [h] at h'; cases h'; rfl
  · have := Track.tag_lt_len h; omega
  · have := Track.tag_lt_len h'; omega
  · rw [h1] at h1'; cases h1'; rfl

include V hh

/-- A record that a thread has gone past did not fail, where the lanes' lists agree. -/
theorem fine_at (hS : Same T H S) (h : T.tag t i = some x) (hs : x.act.isMeet = true) (hv : x.v = 0 ∨ S t.1 (wp t)) (hr : (runs t)[i]? = some r) (hf : Nears runs H t (i + 1)) : r.fails = false := by
  have hz := zero_at V hh hS (.inl h) (hf.le (Nat.le_succ _)) hv
  obtain ⟨-, -, hm⟩ := Track.made h hr
  cases hm with
  | stray _ _ hx => rcases hx.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] at hs <;> cases hs
  | did hmm hd _ _ =>
    rw [hz.2, Nat.add_zero] at hmm; subst hmm
    obtain ⟨arg, ins, hl, hb⟩ := hd.looks hz.1 hs
    have hsd := truth V hh hS (x.m + 1) t i x (.inl h) hs (Nat.lt_succ_self _) hv hr hl (hl.over V hf (Nat.lt_succ_self _) hr)
    by_contra hn
    exact hsd.fine hs hl.agr (hb (Bool.eq_true_of_not_eq_false hn))

/-- How strong the arrival and the wait of the warp's barrier are. -/
theorem wbar_str (h : T.Came t i x) (hx : x.act = .wbar) {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) j (.acc b)) (hc : ∃ c w m, .meet c w full m ∈ b.fp) :
    (∃ v, b.op = .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none v) ∨ ∃ v, b.op = .read (.strong .acquire .cta) (.wait (.reached 32)) v := by
  rcases inside (T := T) V hh hev with hlt | ⟨rfl, y, r, n, hy, -, -, -, -, -, ⟨_, _, h1⟩ | ⟨v, h1⟩⟩
  · have ht : T.tag t i = some x := h.resolve_right fun ⟨h, _⟩ => by omega
    obtain ⟨r, hr⟩ := Track.tag_rec ht
    obtain ⟨-, -, hm⟩ := Track.made ht hr
    obtain ⟨_, n, r1, h3, hr1, h4⟩ := V.he.own_at hev
    cases h3; rw [hr] at hr1; cases hr1
    cases hm with
    | stray _ _ hx' => rw [hx] at hx'; rcases hx'.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | did hmm hd _ _ =>
      rw [hx] at hd
      generalize T.told t i = q at hd
      generalize T.told t (i + 1) = q' at hd
      cases hd with
      | wbar => rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h4 <;> subst h4 <;> [exact .inl ⟨_, rfl⟩; exact .inr ⟨_, rfl⟩]
      | bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at h4
      | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  · cases h1
  · cases h1
    obtain rfl := came_eq h hy
    rw [hx]; exact .inl ⟨v, rfl⟩

/-- **Who comes back from a warp's meeting has heard every lane**, in order where the meeting orders memory. -/
theorem met_all (hS : Same T H S) (h : T.Came t i x) (hs : x.act.isMeet = true) (hv : x.v = 0 ∨ S t.1 (wp t)) {s : Strength Rd} {v : Val} (hb : H.ev b = .own t (t, i) j (.acc ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩)) (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ (a : E) (i' j' : Nat) (s' : Strength (Rd × Wr)) (v' : Val), H.ev a = .own u (u, i') j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s' .rendezvousArrive none v'⟩) ∧ T.Came u i' x ∧ H.Before a b ∧ (x.act.ord = true → H.Sync a b) := by
  obtain ⟨z, hz, hrf, a, ⟨i', k2, s', v', ha, j2, o, y, ho⟩, hco⟩ := Warp.joined V.set.apart V.later V.he (fun ha hlt hw => V.back ha (.inr ⟨rfl, hlt⟩) hw) V.ha (V.all32 hb) (congrArg Fin.val hc) hw (named _)
  obtain ⟨hcm, -⟩ := mates V hh hS (truth V hh hS x.m) h.mem hs rfl hv hc hw (.of ha) ho
  have hC := Warp.meet_counted V.set.apart V.later V.he t.1 (wp t) full x.m
  have hA : ∀ a, a ∈ (Exec.Counted.finite V.he (.meet t.1 (wp t) full x.m)).toFinset ↔ H.Arrival (.meet t.1 (wp t) full x.m) a := by simp
  obtain ⟨h1, h2⟩ := counted_chain V.ha hC hA hb ⟨_, _, _, _, _, ha⟩ hz hrf hco
  refine ⟨a, i', k2, s', v', ha, hcm, h1, fun ho => ?_⟩
  have hx : x.act = .wbar := by revert ho; cases x.act <;> first | exact fun _ => rfl | (intro h; cases h)
  obtain ⟨_, h3⟩ := (wbar_str V hh hcm hx ha ⟨_, _, _, List.mem_singleton_self _⟩).resolve_right fun ⟨_, h⟩ => by cases h
  obtain ⟨_, h4⟩ := (wbar_str V hh h hx hb ⟨_, _, _, List.mem_singleton_self _⟩).resolve_left fun ⟨_, h⟩ => by cases h
  cases h3; cases h4
  have ms : H.MorallyStrong a b := .of_cta ha hb (by rw [V.cta_own ha, V.cta_own hb, hc]) rfl rfl
  exact Sync.of_obs (h2 ms) (by simp [Exec.rel, acc?, ha, Op.rel]) (heads_own hb rfl (by simp [Op.query])) (by simp [Exec.acq, acc?, hb, Op.acq]) ms (by rintro rfl; rw [ha] at hb; cases hb)

/-! ## The block's barrier 6 -/

/-- Who touches it. -/
theorem bar_acc {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) j (.acc b)) (hl : Loc.bar c 6 ∈ b.fp) : c = t.1 ∧ ∃ x, T.tag t i = some x ∧
    ((x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) ∧ (∃ v, b = ⟨[.bar c 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩) ∨ x.act = .barSync 6 160 ∧ ∃ (p : Nat) (v : Val), b = ⟨[.bar c 6], .read (.strong .acquire .cta) (.wait (.past p)) v⟩) := by
  have nb {c' o n : Nat} (h : Loc.bar c 6 ∈ by_ c' o n) : False := no_byte V hh h fun c o h => by rw [sm_eq] at h; cases h
  rcases touch (T := T) V hh hev with ⟨x, m, ht, -, hA⟩ | h
  · have hF := (stands (Track.mem ht)).2
    generalize hx : x.act = y at hA hF
    cases hA
    case barA h =>
      cases List.mem_singleton.1 hl
      rcases h with rfl | rfl
      · obtain ⟨-, -, -, rfl⟩ := hF; exact ⟨rfl, x, ht, .inl ⟨.inl hx, _, rfl⟩⟩
      · obtain ⟨-, ⟨-, -, rfl⟩ | ⟨h, -⟩⟩ := hF
        · exact ⟨rfl, x, ht, .inl ⟨.inr hx, _, rfl⟩⟩
        · cases h
    case barW =>
      cases List.mem_singleton.1 hl
      obtain ⟨-, ⟨-, -, rfl⟩ | ⟨h, -⟩⟩ := hF
      · exact ⟨rfl, x, ht, .inr ⟨hx, _, _, rfl⟩⟩
      · cases h
    case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl; cases h
    case scale => obtain ⟨_, _, h⟩ := ((‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ hl).1; cases h
    case meetA | meetW | cluA | cluW | tmem | hand => cases List.mem_singleton.1 hl
    all_goals exact (nb hl).elim
  · rcases h _ hl with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- Its record: an arrival alone in its stage, and behind it a wait for the phase that it read. -/
theorem bar_rec (ht : T.tag t i = some x) (hr : (runs t)[i]? = some r) (hf : r.fails = false ∨ ∃ (j n : Nat) (b : Access Loc Empty .thread), (r.own[j]?).bind (·[n]?) = some (.acc b)) (hx : x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) : ∃ v, r.own[2]? = some [.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩] ∧
    (x.act = .barSync 6 160 → ∃ v', r.own[3]? = some [.acc ⟨[.bar t.1 6], .read (.strong .acquire .cta) (.wait (.past v.phase)) v'⟩]) := by
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  cases hm with
  | stray _ _ h => rcases hx with hx | hx <;> rw [hx] at h <;> rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | did hmm hd _ _ =>
    rcases hx with hx | hx <;> rw [hx] at hd ⊢ <;> generalize T.told t i = q at hd <;> generalize T.told t (i + 1) = q' at hd <;> cases hd
    case inl.barArr => exact ⟨_, rfl, nofun⟩
    case inr.barSync => exact ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩
    case inl.bad | inr.bad =>
      rcases hf with hf | ⟨j, n, b, hf⟩
      · simp [StepOut.fails] at hf
      · rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hf
    case inl.loose | inr.loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

theorem bar_one (ht : T.tag t i = some x) (hx : x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) {j j' : Nat} {v v' : Val} (h : H.ev e = .own t (t, i) j (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩))
    (h' : H.ev e' = .own t (t, i) j' (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v'⟩)) : e = e' ∧ j = 2 := by
  obtain ⟨_, n, r, h3, hr, h4⟩ := V.he.own_at h
  cases h3
  obtain ⟨_, n', r1, h3, hr1, h4'⟩ := V.he.own_at h'
  cases h3; rw [hr] at hr1; cases hr1
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  obtain ⟨w, h2, -⟩ := bar_rec V hh ht hr (.inr ⟨_, _, _, h4⟩) hx
  have key {j n : Nat} {v : Val} (h : (r.own[j]?).bind (·[n]?) = some (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩)) : j = 2 := by
    cases hm with
    | stray _ _ h => rcases hx with hx | hx <;> rw [hx] at h <;> rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | did hmm hd _ _ =>
      rcases hx with hx | hx <;> rw [hx] at hd <;> generalize T.told t i = q at hd <;> generalize T.told t (i + 1) = q' at hd <;> cases hd
      case inl.barArr => rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h ⊢
      case inr.barSync => rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h ⊢
      case inl.bad | inr.bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at h
      case inl.loose | inr.loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  obtain rfl := key h4
  obtain rfl := key h4'
  exact ⟨V.only hr h2 h h', rfl⟩

/-- **Who comes back from the block's barrier 6 has heard all lanes of the warps that go by the base of Tensor Memory**, in order. -/
theorem bar_all {p : Nat} {v : Val} (hb : H.ev b = .own t (t, i) j (.acc ⟨[.bar t.1 6], .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) (hc : u.1 = t.1) (hw : wp u = 0 ∨ 4 ≤ wp u) :
    ∃ (a : E) (i' : Nat) (x : Entry) (v' : Val), H.ev a = .own u (u, i') 2 (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v'⟩) ∧ T.tag u i' = some x ∧ (x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) ∧ H.Sync a b := by
  classical
  let A := V.he.finite_noninitial.toFinset.filter fun e => H.Writes e ∧ H.In e (.bar t.1 6)
  have who {a : E} (ha : a ∈ A) : ∃ (u : Thread k) (i : Nat) (x : Entry) (v : Val), u.1 = t.1 ∧ H.ev a = .own u (u, i) 2 (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩) ∧ T.tag u i = some x ∧ (x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) := by
    obtain ⟨hi, hw, hl⟩ := Finset.mem_filter.1 ha
    have hi := V.he.finite_noninitial.mem_toFinset.1 hi
    cases hev : H.ev a with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own u r j y =>
      obtain ⟨i, _, _, rfl, -, -⟩ := V.he.own_at hev
      cases y with
      | acc b =>
        obtain ⟨hc, x, ht, ⟨hx, v, rfl⟩ | ⟨hx, _, _, rfl⟩⟩ := bar_acc V hh (T := T) hev (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl)
        · have hc : u.1 = t.1 := Fin.ext hc.symm
          rw [← hc] at hev ⊢
          obtain ⟨-, rfl⟩ := bar_one V hh ht hx hev hev
          exact ⟨u, i, x, v, rfl, rfl, ht, hx⟩
        · simp [Exec.Writes, acc?, hev, Op.writes] at hw
      | _ => simp [Exec.Writes, acc?, hev] at hw
    | unit i0 b =>
      exfalso
      rcases V.set.unit_plain V.later V.he hev _ (show Loc.bar t.1 6 ∈ b.fp by simpa [Exec.In, Exec.fp, hev] using hl) with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  have harr : ∀ a ∈ A, ∃ t' r k' s u, H.ev a = .own t' r k' (.acc ⟨[.bar t.1 6], .rmw s (.bar (160, none) 0 160 1) none u⟩) := fun a ha => by
    obtain ⟨u, i, x, v, -, h, -⟩ := who ha; exact ⟨_, _, _, _, _, h⟩
  have hone : ∀ e l', H.In e (.bar t.1 6) → H.In e l' → l' = .bar t.1 6 := fun e l' hl hl' => by
    cases hev : H.ev e with
    | init l v => simp only [Exec.In, Exec.fp, hev, List.mem_singleton] at hl hl'; rw [hl', hl]
    | own u r j y =>
      obtain ⟨i, n, r', rfl, hr, hz⟩ := V.he.own_at hev
      simp only [Exec.In, Exec.fp, hev] at hl hl'
      cases y with
      | acc b => obtain ⟨hc, x, ht, ⟨hx, v, rfl⟩ | ⟨hx, _, _, rfl⟩⟩ := bar_acc V hh (T := T) hev hl <;> exact List.mem_singleton.1 hl'
      | meet l o ins =>
        obtain ⟨_, m, -, -, h⟩ := (Warp.later_meets (V.later u).choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt (rs := runs) (t := u) (i := i) (k := j) (j := n) (by simp only [ownAt, hr, Option.bind_some]; exact hz))
        rw [← List.mem_singleton.1 hl] at h; cases h
      | _ => cases hl
    | unit i0 b =>
      simp only [Exec.In, Exec.fp, hev] at hl
      rcases V.set.unit_plain V.later V.he hev _ hl with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  have hinit : ∀ w, H.IsInit w → H.In w (.bar t.1 6) → H.wv w = .bar ⟨[], 0, (0, none), 0⟩ := fun w hw hl => by rw [V.init_val hw hl]; rfl
  have hwA : ∀ w, H.Writes w → H.In w (.bar t.1 6) → H.IsInit w ∨ w ∈ A := fun w hw hl => (em (H.IsInit w)).imp_right fun hi => Finset.mem_filter.2 ⟨V.he.finite_noninitial.mem_toFinset.2 hi, hw, hl⟩
  -- each thread arrives once
  let P := (Finset.range 256).filter fun p => p < 32 ∨ 128 ≤ p
  have hP : P.card = 160 := by decide +kernel
  have hwho : ∀ a ∈ A, ∃ (u : Thread k) (i : Nat) (x : Entry) (v : Val), u.1 = t.1 ∧ H.ev a = .own u (u, i) 2 (.acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v⟩) ∧ T.tag u i = some x ∧ (x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) := fun a ha => who ha
  haveI : Nonempty (Thread k) := ⟨t⟩
  haveI : Nonempty Entry := ⟨elect0⟩
  choose! U I X Z h1 h2 h3 h4 using hwho
  have hent {a : E} (ha : a ∈ A) : (U a).2.val ∈ P ∧ X a = if wp (U a) = 0 then op 822 (m0 0 + 2) (.barArr 6 160) else op 1094 (m0 (wp (U a))) (.barSync 6 160) := by
    have hF := (stands (Track.mem (h3 a ha))).2
    have := V.set.tid (U a)
    have hd : wp (U a) = (U a).2.val / 32 := rfl
    rcases h4 a ha with hx | hx <;> rw [hx] at hF <;> simp only at hF
    · obtain ⟨hF, h0, -⟩ := hF
      rw [h0, ite_eq_left rfl]; rw [h0] at hF
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 this, .inl (by omega)⟩, hF⟩
    · obtain ⟨h0, ⟨hF, -⟩ | ⟨h, -⟩⟩ := hF
      · rw [ite_eq_right (by omega)]
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 this, .inr (by omega)⟩, hF⟩
      · cases h
  have hinj : Set.InjOn (fun a => (U a).2.val) A := fun a ha a' ha' h => by
    have hU : U a = U a' := Prod.ext ((h1 a ha).trans (h1 a' ha').symm) (Fin.ext h)
    have hX : X a = X a' := by rw [(hent ha).2, (hent ha').2, hU]
    have h5 := h3 a ha; have h6 := h3 a' ha'
    rw [hU, hX] at h5
    have h7 := h2 a ha; have h8 := h2 a' ha'
    rw [hU, Track.tag_eq V h5 h6, ← h1 a' ha'] at h7
    rw [← h1 a' ha'] at h8
    exact (bar_one V hh h6 (h4 a' ha') h7 h8).1
  have hmaps : ∀ a ∈ A, (U a).2.val ∈ P := fun a ha => (hent ha).1
  have hle : A.card ≤ 160 := hP ▸ Finset.card_le_card_of_injOn _ hmaps hinj
  have hsum : ∑ b ∈ A, 1 ≤ 160 := by simpa using hle
  -- the wait is for the first phase
  obtain ⟨-, x, ht, ⟨-, _, h⟩ | ⟨hx, -⟩⟩ := bar_acc V hh (T := T) hb (List.mem_singleton_self _)
  · cases h
  obtain ⟨_, n, r, h5, hr, h6⟩ := V.he.own_at hb
  cases h5
  obtain ⟨v0, h7, h8⟩ := bar_rec V hh ht hr (.inr ⟨_, _, _, h6⟩) (.inr hx)
  obtain ⟨v1, h8⟩ := h8 hx
  have hj : 2 < j ∧ p = v0.phase := by
    obtain ⟨-, -, hm⟩ := Track.made ht hr
    cases hm with
    | stray _ _ h => rw [hx] at h; rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    | did hmm hd _ _ =>
      rw [hx] at hd; generalize T.told t i = q at hd; generalize T.told t (i + 1) = q' at hd; cases hd
      case barSync => simp [met] at h7; subst h7; rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h6 ⊢; exact h6.1.symm
      case bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at h6
      case loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  obtain ⟨a0, ha0⟩ := V.back hb (.inr ⟨rfl, hj.1⟩) (z := .acc ⟨[.bar t.1 6], .rmw (.strong (.relaxed, .release) .cta) (.bar (160, none) 0 160 1) none v0⟩) (n := 0) (by simp [ownAt, hr, h7])
  have ha0A : a0 ∈ A := Finset.mem_filter.2 ⟨V.he.finite_noninitial.mem_toFinset.2 (not_init_own ha0), by simp [Exec.Writes, acc?, ha0, Op.writes], by simp [Exec.In, Exec.fp, ha0, Ev.fp]⟩
  have hph := bar_phase V.ha hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) a0 ha0A
  obtain rfl : p = 0 := by rw [hj.2]; simpa [Exec.rv, acc?, ha0, Op.rv?] using hph
  have hobs := bar_obs V.ha hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) hb
  -- all have come
  have hcard : 160 ≤ A.card := by
    have hrd : H.Reads b := by simp [Exec.Reads, acc?, hb, Op.reads]
    have hbl : H.In b (.bar t.1 6) := by simp [Exec.In, Exec.fp, Ev.fp, hb]
    have hans := V.ha.blocks_answers hb (by simp [Op.blocks])
    have hrv0 : H.rv b = v := by simp [Exec.rv, hb, Op.rv?, acc?]
    obtain ⟨w, hrf⟩ := V.ha.wf.rf_total b _ hrd hbl
    obtain ⟨hww, -, hlw, -⟩ := V.ha.wf.rf_wf w _ b hrf
    rcases hwA w hww hlw with hwi | hw
    · have hrv := V.ha.rv_one hone hrf (by simp [hinit w hwi hlw, Val.obj])
      rw [hrv0, hinit w hwi hlw] at hrv
      rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans
    · obtain ⟨c, hc, hc'⟩ := bar_state V.ha hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) w hw
      have hwn : w ∉ A.filter (H.co · w) := fun hm' => V.ha.wf.co_irrefl w (Finset.mem_filter.1 hm').2
      have h9 := Finset.card_le_card (Finset.insert_subset hw (Finset.filter_subset (H.co · w) A))
      rw [Finset.card_insert_of_notMem hwn] at h9
      by_contra hlt
      have hwv : H.wv w = ((Upd.bar (160, none) 0 160 1).eval (H.rv w)).getD (H.rv w) := by
        obtain ⟨t, r, k, s, u, he⟩ := harr w hw
        simp [Exec.wv, Exec.rv, he, Op.rv?, acc?]
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at hc hc'
      have : ∃ s, H.wv w = .bar ⟨[], s, (160, none), 0⟩ := by
        rw [hwv, hc]
        rcases hc' with rfl | h0
        · refine ⟨(A.filter (H.co · w)).card + 1, ?_⟩
          simp [Upd.eval, BarState.arrive]; omega
        · rw [h0]; exact ⟨1, by simp [Upd.eval, BarState.arrive]⟩
      obtain ⟨s, h10⟩ := this
      have hrv := V.ha.rv_one hone hrf (by simp [h10, Val.obj])
      rw [hrv0, h10] at hrv
      rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans
  have hu : u.2.val ∈ A.image fun a => (U a).2.val := by
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps) (by rw [Finset.card_image_of_injOn hinj, hP]; exact hcard)]
    have := V.set.tid u
    have hd : wp u = u.2.val / 32 := rfl
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 this, by omega⟩
  obtain ⟨a, ha, hua⟩ := Finset.mem_image.1 hu
  obtain rfl : U a = u := Prod.ext ((h1 a ha).trans hc.symm) (Fin.ext hua)
  have hev := h2 a ha
  have ms : H.MorallyStrong a b := .of_cta hev hb (by rw [V.cta_own hev, V.cta_own hb, hc]) rfl rfl
  exact ⟨a, _, _, _, hev, h3 a ha, h4 a ha, Sync.of_obs (.inr ⟨hobs a ha, ms⟩) (by simp [Exec.rel, acc?, hev, Op.rel]) (heads_own hb rfl (by simp [Op.query])) (by simp [Exec.acq, acc?, hb, Op.acq]) ms (by rintro rfl; rw [hev] at hb; cases hb)⟩
end
end Lachesis.GemmListener
