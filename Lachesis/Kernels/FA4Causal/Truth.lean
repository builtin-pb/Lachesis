import Kernels.FA4Causal.View
import Kernels.FA4Causal.Asc

/-! # What the threads hear is right

By a clock on the places of the traces: before the tiles; then for each tile first its meetings, then the reading of its answer. At one time of the clock the meetings go by their number in the warp: no lane hears anything there but what the plan has the others offer, for whoever offers something else has gone wrong before. What is read of an answer is right by the ring of the scheduler's two barriers (`Clc`), which needs the meetings of the tiles up to that one, and of whoever has gone wrong behind them only what `Table` says of any thread. This serves whole executions, the done part of a stall, and what is issued before and after a failure.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-! ## Records and their meetings -/

section
variable {c w l m : Nat} {a : Act} {r : Rec} {st : List (Ev Loc)} {l' : Loc} {o : Offer} {ins : Offers}

theorem mem_mets {site arg : Nat} {ord : Bool} {told : Told} (hs : st ∈ met c w m site arg ord told) (hm : Ev.meet l' o ins ∈ st) : l' = .meet c w full m ∧ o = ⟨site, arg⟩ ∧ ins = told.ins := by
  simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp at hm
  exact hm

/-- What a planned record offers. -/
theorem Did.meets (h : Did k q c w l m a r) (hs : st ∈ r.own) (hm : Ev.meet l' o ins ∈ st) : l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off w l, o.arg = v) := by
  have key {site arg : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (hr : ∀ st ∈ rest, Ev.meet l' o ins ∉ st) (hs : st ∈ met c w m site arg ord told ++ rest) (ha : a.site = some site) (hv : ∀ v ∈ a.off w l, arg = v) :
      l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off w l, o.arg = v) := by
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨rfl, rfl, -⟩ := mem_mets hs hm; exact ⟨rfl, ha, hv⟩
    · exact (hr st hs hm).elim
  cases h
  case regs | tcwait | allocLane => exact key (by simp [allocLast]) hs rfl (by simp [Act.off])
  case bar waits _ _ _ => rw [List.append_assoc] at hs; exact key (by cases waits <;> simp) hs rfl (by simp [Act.off])
  case shfl | elect | wbar | vote => exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case tcld | tcst =>
    rcases List.mem_cons.1 hs with rfl | hs
    · simp at hm
    · exact key (rest := []) (by simp) (by simpa using hs) rfl (by simp [Act.off])
  case allocLead => exact key (by simp [allocAgain, allocLast]) hs rfl (by simp [Act.off])
  case relinq | dealloc => exact key (by split <;> simp) hs rfl (by simp [Act.off])
  all_goals exfalso
  all_goals simp at hs
  all_goals first | (subst hs; simp at hm; done) | (rcases hs with rfl | rfl <;> simp at hm; done)

/-- And one that looks like an entry's. -/
theorem Shape.meets {t : Thread k} {s0 s1 : State} (hp : d.paired = false) {i j : Nat} (h : Shape k q c w l m a r) (hv : Valid (env k d t) s0 r s1) (hm : (r.own[i]?).bind (·[j]?) = some (.meet l' o ins)) :
    l' = .meet c w full m ∧ a.site = some o.site ∧ (∀ v ∈ a.off w l, o.arg = v) := by
  cases h with
  | plain hs h =>
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
    have := (h.meets (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)).2.1
    rw [hs] at this; cases this
  | bad hs ha hb hn =>
    rcases i with _ | i <;> rcases j with _ | j <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, hs, ha⟩
  | @met site arg told rest hs ha hn =>
    obtain ⟨_, _, -, hF⟩ := Warp.step_fp (Warp.env_pair hp t) hv
    obtain ⟨pre, _, _, _, _, -, -, -, hp, hc⟩ := Warp.meet_word (fun _ c w μ m h => Warp.placed_nm h c w μ m rfl) hF (k := 0) (j := 1) (by simp [FA4Causal.met]; rfl) (List.mem_singleton_self _)
    have h0 : pre.length = 0 := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, h⟩ <;> [exact h.symm; omega; cases h]
    obtain ⟨rfl, rfl⟩ := hp _ _ _ _ _ hm
    rw [h0] at hm
    simp [FA4Causal.met] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, hs, ha⟩
  | @tcBad site op x n ins' u hs e hb hu =>
    rcases i with _ | _ | i <;> rcases j with _ | j <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨rfl, hs, ?_⟩; cases a <;> simp [Act.issues, Act.off] at e ⊢ <;> simp [e]
  | @tc site op x n told u hs e hu =>
    obtain ⟨_, _, -, hF⟩ := Warp.step_fp (Warp.env_pair hp t) hv
    obtain ⟨pre, _, _, _, _, -, -, -, hp, hc⟩ := Warp.meet_word (fun _ c w μ m h => Warp.placed_nm h c w μ m rfl) hF (k := 1) (j := 1) (by simp [FA4Causal.met]; rfl) (List.mem_singleton_self _)
    have h0 : pre.length = 1 := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, h⟩ <;> [exact h.symm; omega; cases h]
    obtain ⟨rfl, rfl⟩ := hp _ _ _ _ _ hm
    rw [h0] at hm
    simp [FA4Causal.met] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨rfl, hs, ?_⟩; cases a <;> simp [Act.issues, Act.off] at e ⊢ <;> simp [e]
end

theorem Quiet.no_meet {r : Rec} {i j : Nat} {l : Loc} {o : Offer} {ins : Offers} (h : Quiet r) : (r.own[i]?).bind (·[j]?) ≠ some (.meet l o ins) := by
  intro hm
  obtain ⟨-, h | ⟨st, h, hq⟩⟩ := h
  · simp [h] at hm
  · rcases i with _ | i <;> simp [h] at hm
    exact hq _ (List.mem_of_getElem? hm)

/-- Later records meet later. -/
theorem meets_mono {t : Thread k} : ∀ {rs : List Rec} {s : State}, Prog.Later (env k d t) s rs → ∀ {i i' : Nat}, i < i' → ∀ {k1 j1 k2 j2 c w m c' w' m' : Nat} {o o' : Offer} {y y' : Offers},
    ((rs[i]?).bind fun r => (r.own[k1]?).bind (·[j1]?)) = some (.meet (.meet c w full m) o y) → ((rs[i']?).bind fun r => (r.own[k2]?).bind (·[j2]?)) = some (.meet (.meet c' w' full m') o' y') → m < m'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | r0 :: rs, s, ⟨z, s1, hv, hr⟩, i, i', hi, k1, j1, k2, j2, c, w, m, c', w', m', o, o', y, y', h, h' => by
    obtain ⟨i', rfl⟩ : ∃ q, i' = q + 1 := ⟨i' - 1, by omega⟩
    cases i with
    | zero =>
      obtain ⟨_, m1, hm1, -, hlm⟩ := (Warp.later_meets hr).2 _ _ _ (Warp.meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) h')
      obtain ⟨hlt, hl0⟩ := Warp.next_meets hv
      rw [ite_eq_left ⟨_, _, _, ⟨k1, j1, h⟩⟩] at hlt
      obtain ⟨_, -, hl0⟩ := hl0 _ _ _ ⟨k1, j1, h⟩
      rw [show (env k d t).meet = .meet t.1 (wp t) from rfl] at hl0 hlm
      cases hl0; cases hlm; omega
    | succ i => exact meets_mono (i := i) (i' := i') ⟨z, hr⟩ (by omega) (by simpa using h) (by simpa using h')

theorem run_at {t : Thread k} : ∀ {rs : List Rec} {s z : State} {i : Nat} {r : Rec}, Run (env k d t) s rs z → rs[i]? = some r → ∃ s0 s1, Valid (env k d t) s0 r s1
  | [], _, _, _, _, _, h => by simp at h
  | r0 :: rs, s, z, i, r, ⟨s1, hv, hr⟩, h => by
    cases i with
    | zero => cases h; exact ⟨_, _, hv⟩
    | succ i => exact run_at (rs := rs) hr h

/-- A record that looks like an entry's and is not as it should be: it is at a meeting, which failed or whose wait is in it; or it was told something wrong by memory, by one of its loads. -/
theorem Shape.parts {c w l m : Nat} {a : Act} {r : Rec} (h : Shape k q c w l m a r) (ho : ¬(Right c w m a r ∧ Heeds a r)) :
    (¬Right c w m a r ∧ (∃ (i j : Nat) (o : Offer) (ins : Offers), (r.own[i]?).bind (·[j]?) = some (Ev.meet (Loc.meet c w full m) o ins)) ∧ a.site.isSome ∧
      (Bad a r ∨ ∃ (i j : Nat) (sem : Strength Rd) (v : Val), (r.own[i]?).bind (·[j]?) = some (Ev.acc ⟨[Loc.meet c w full m], .read sem (.wait (.reached 32)) v⟩))) ∨
    (Tells a ∧ a.site = none ∧ Did k q c w l m a r) := by
  by_cases hr : Right c w m a r
  · right
    have hh : ¬Heeds a r := fun h' => ho ⟨hr, h'⟩
    have ht : Tells a := by cases a <;> first | (exact (hh trivial).elim) | exact .inl ⟨_, rfl⟩ | exact .inr rfl
    have hs : a.site = none := by rcases ht with ⟨_, rfl⟩ | rfl <;> rfl
    refine ⟨ht, hs, ?_⟩
    cases h with
    | plain _ h => exact h
    | bad hs' | met hs' | tcBad hs' | tc hs' => rw [hs] at hs'; cases hs'
  · refine .inl ⟨hr, ?_⟩
    cases h with
    | plain hs h =>
      refine (hr fun st hst o ins hm => ?_).elim
      have := (h.meets hst hm).2.1
      rw [hs] at this; cases this
    | @bad site arg ins hs ha hb hn => exact ⟨⟨0, 0, _, _, rfl⟩, by rw [hs]; rfl, .inl ⟨by rw [hs]; rfl, by simp⟩⟩
    | met hs ha hn => exact ⟨⟨0, 0, _, _, rfl⟩, by rw [hs]; rfl, .inr ⟨1, 0, _, _, rfl⟩⟩
    | tcBad hs e hb hv => exact ⟨⟨1, 0, _, _, rfl⟩, by rw [hs]; rfl, .inl ⟨by rw [hs]; rfl, by simp⟩⟩
    | tc hs e hv => exact ⟨⟨1, 0, _, _, rfl⟩, by rw [hs]; rfl, .inr ⟨2, 0, _, _, rfl⟩⟩

/-- A record that says what is wrong counts: its meeting failed, or its wait there is over, or it was told so. -/
def Counts (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (u : Thread k) (i : Nat) (x : Item) (r : Rec) : Prop :=
  (¬Right u.1 (wp u) x.m x.act r ∧ ((Bad x.act r ∧ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) ∨
    ∃ (e : E) (j : Nat) (sem : Strength Rd) (v : Val), H.ev e = .own u (u, i) j (.acc ⟨[.meet u.1 (wp u) full x.m], .read sem (.wait (.reached 32)) v⟩))) ∨
  (Tells x.act ∧ ∀ (j : Nat) (y : Ev Loc), (r.own[0]?).bind (·[j]?) = some y → ∃ e, H.ev e = .own u (u, i) 0 y)

/-- How far all threads are on their plans. -/
abbrev Lanes (d : KDecoded) (q : Call) (pre runs : Thread k → List Rec) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (z : Thread k → State) : Prop := ∀ t, Lane k d q pre runs t (P t) (Q t) (ts t) (F' t) (z t)

/-- Nothing wrong counts, of what a thread in block `c` comes to before time `N`. -/
def Clean (runs P Q : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (F' : Thread k → List Item) (c N : Nat) : Prop :=
  ∀ (u : Thread k) (x : Item) (r : Rec) (rs : List Rec) (F'' : List Item), u.1.val = c → Q u = r :: rs → F' u = x :: F'' → ¬Ok k u x r → clock (wp u) x.toEntry < N → ¬Counts runs H u (P u).length x r

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i j k' m c w : Nat} {o o' : Offer} {ins ins' : Offers} {r : Rec} {x : Item}
include V L


/-- The records of a thread that stops at a wrong one, up to that. -/
theorem stop_rec {rs : List Rec} (hQ : Q u = r :: rs) : (pre u)[(P u).length]? = some r ∧ (runs u)[(P u).length]? = some r := by
  have h0 : (pre u)[(P u).length]? = some r := by rw [(L u).eq, hQ]; simp
  obtain ⟨tl, he, -⟩ := (L u).tail
  exact ⟨h0, by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1, h0]⟩

/-- What is there of a thread behind the record where it stops makes that count. -/
theorem counts_of {rs : List Rec} {F'' : List Item} (hQ : Q u = r :: rs) (hF : F' u = x :: F'') (ho : ¬Ok k u x r) (hi : (P u).length < i)
    (hp : (∃ (e : E) (k'' : Nat) (y : Ev Loc), H.ev e = .own u (u, i) k'' y) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) : Counts runs H u (P u).length x r := by
  obtain ⟨h0, h1⟩ := stop_rec V L hQ
  have hin {k1 j1 : Nat} {y : Ev Loc} (hy : (r.own[k1]?).bind (·[j1]?) = some y) : ∃ e, H.ev e = .own u (u, (P u).length) k1 y := by
    have hy : ownAt runs u (P u).length k1 j1 = some y := by simp [ownAt, h1, hy]
    rcases hp with ⟨e, k'', y', he'⟩ | ha
    · exact V.back he' (.inl hi) hy
    · exact ha hy
  have hE := (L u).ends
  rw [hQ, hF] at hE
  cases hE with
  | untold h o =>
    exfalso
    refine o fun st hst fp v hm hfix a hi => ?_
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, hev⟩ := hin (k1 := k1) (j1 := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
    exact V.heard hev hfix hi
  | wrong hx _ hb =>
    rcases hx.parts ho with ⟨hr, -, -, hc⟩ | ⟨ht, -, -⟩
    · refine .inl ⟨hr, ?_⟩
      rcases hc with hb' | ⟨i1, j2, sem, v, hw⟩
      · rcases V.all with ha | ha
        · obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hb hb')
          obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
          obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
          obtain ⟨e, hev⟩ := hin (k1 := k1) (j1 := j1) (y := .fail) (by simp [hk, hj1])
          exact (ha _ _ _ _ hev).elim
        · exact .inl ⟨hb', ha⟩
      · obtain ⟨e, hev⟩ := hin hw
        exact .inr ⟨e, i1, sem, v, hev⟩
    · exact .inr ⟨ht, fun j y hy => hin hy⟩
/-- An entry that a thread has done has its record. -/
theorem done_rec {G : List Item} (e : plan q runs u = G ++ F' u) {y : Item} (hy : y ∈ G) : ∃ i r', i < (P u).length ∧ (P u)[i]? = some r' ∧ Is k q u y r' := by
  have h1 := (L u).path.split
  have : G = (ts u).filterMap id := List.append_cancel_right (e.symm.trans h1.1)
  rw [this] at hy
  obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho
  have hl : i < (P u).length := by rw [← h1.2]; exact (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨i, _, hl, List.getElem?_eq_getElem hl, ?_⟩
  rcases (L u).path.at (List.getElem?_eq_getElem hl) with ⟨h2, -⟩ | ⟨x, -, h2, h3, -⟩
  · rw [hi] at h2; cases h2
  · rw [hi] at h2; cases h2; exact h3

omit V L in
/-- A record of a meeting's entry shows the meeting. -/
theorem _root_.Lachesis.FA4Causal.Did.shows {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) (hs : a.site.isSome) : ∃ (i j : Nat) (o : Offer) (ins : Offers), (r.own[i]?).bind (·[j]?) = some (.meet (.meet c w full m) o ins) := by
  cases h <;> first | exact ⟨0, 0, _, _, rfl⟩ | exact ⟨1, 0, _, _, rfl⟩ | cases hs

/-- **What a lane offers is what the plan has it offer**, if nothing wrong counts at an earlier meeting. -/
theorem offer (ih : ∀ u : Thread k, u.1.val = c → wp u = w → ∀ x r rs F'', Q u = r :: rs → F' u = x :: F'' → ¬Ok k u x r → x.m < m ∨ x.act.site = none ∧ x.m ≤ m → ¬Counts runs H u (P u).length x r)
    (ho : ownAt runs u i k' j = some (.meet (.meet c w full m) o ins))
    (hp : (∃ (e : E) (k'' : Nat) (y : Ev Loc), H.ev e = .own u (u, i) k'' y) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) :
    u.1.val = c ∧ wp u = w ∧ ∃ x ∈ plan q runs u, x.m = m ∧ x.act.site = some o.site ∧ (∀ v ∈ x.act.off (wp u) (ln u), o.arg = v) := by
  obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨tl, he, ht⟩ := (L u).tail
  have e1 := (L u).eq
  have pre_ {r' : Rec} {i : Nat} (hr : (pre u)[i]? = some r') : (runs u)[i]? = some r' := by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr]
  -- what a record made at a step says
  have own {a : Act} {r' : Rec} {m' i j k' : Nat} {l : Loc} {o : Offer} {ins : Offers} (hr' : (pre u)[i]? = some r') (h : Shape k q u.1 (wp u) (ln u) m' a r') (hj : (r'.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
      l = .meet u.1 (wp u) full m' ∧ a.site = some o.site ∧ (∀ v ∈ a.off (wp u) (ln u), o.arg = v) := by
    obtain ⟨s0, s1, hv⟩ := run_at (L u).run hr'
    exact h.meets V.set.dec.paired hv hj
  have fin {x : Item} (hx : x ∈ plan q runs u) (hr' : (pre u)[i]? = some r) (h : Shape k q u.1 (wp u) (ln u) x.m x.act r) :
      u.1.val = c ∧ wp u = w ∧ ∃ x ∈ plan q runs u, x.m = m ∧ x.act.site = some o.site ∧ (∀ v ∈ x.act.off (wp u) (ln u), o.arg = v) := by
    obtain ⟨h1, h2, h3⟩ := own hr' h hj
    cases h1
    exact ⟨rfl, rfl, x, hx, rfl, h2, h3⟩
  by_cases h1 : i < (P u).length
  · have hr1 : (P u)[i]? = some r := by
      rw [he, e1, List.append_assoc, List.getElem?_append_left h1] at hr; exact hr
    rcases (L u).path.at hr1 with ⟨-, hq, -⟩ | ⟨x, hx, -, hd, -⟩
    · exact (hq.no_meet hj).elim
    · obtain ⟨st, a, b⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨h1, h2, h3⟩ := hd.meets (List.mem_of_getElem? a) (List.mem_of_getElem? b)
      cases h1
      exact ⟨rfl, rfl, x, hx, rfl, h2, h3⟩
  -- the record is the thread's next one, or past it
  have out : pre u = P u → tl = [] → False := fun h h' => by
    rw [he, h', List.append_nil, h] at hr
    exact h1 (List.getElem?_eq_some_iff.1 hr).1
  have hE := (L u).ends
  generalize hQ : Q u = q' at hE
  generalize hF : F' u = f at hE
  rw [hQ] at e1
  cases hE with
  | live hv =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · obtain ⟨_, _, hv⟩ := hv; exact (hn.2 _ _ hv).elim
  | over hx =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · exact (hn.1 hx).elim
  | @untold r0 rs _ hq ho' =>
    have hr0 : (pre u)[(P u).length]? = some r0 := by rw [e1]; simp
    have hne : i ≠ (P u).length := fun e => by
      rw [e, pre_ hr0] at hr; cases hr; exact hq.no_meet hj
    refine (ho' fun st hst fp v hm hfix a hi => ?_).elim
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    have hy : ownAt runs u (P u).length k1 j1 = some (.acc ⟨fp, .read .weak .ret v⟩) := by simp [ownAt, pre_ hr0, hk, hj1]
    have : ∃ e, H.ev e = .own u (u, (P u).length) k1 (.acc ⟨fp, .read .weak .ret v⟩) := by
      rcases hp with ⟨e, k'', y', he'⟩ | ha
      · exact V.back he' (.inl (by omega)) hy
      · exact ha hy
    obtain ⟨e, hev⟩ := this
    exact V.heard hev hfix hi
  | @wrong x r0 rs F'' hx ho' hb =>
    obtain ⟨hr0, hr0'⟩ := stop_rec V L hQ
    have hxp : x ∈ plan q runs u := by rw [(L u).path.split.1, hF]; simp
    by_cases hi : i = (P u).length
    · subst hi
      have : r = r0 := by rw [hr0'] at hr; exact (Option.some.inj hr).symm
      subst this
      exact fin hxp hr0 hx
    · have hlt : (P u).length < i := by omega
      obtain ⟨_, m1, -, -, hl⟩ := (Warp.later_meets (V.later u).choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt (rs := fun _ : Unit => runs u) (t := ()) (show ownAt (fun _ : Unit => runs u) () i k' j = some (.meet (.meet c w full m) o ins) from ho))
      rw [show (env k d u).meet = .meet u.1 (wp u) from rfl] at hl
      cases hl
      refine (ih u rfl rfl x r0 rs F'' hQ hF ho' ?_ (counts_of V L hQ hF ho' hlt hp)).elim
      rcases hx.parts ho' with ⟨-, ⟨k1, j1, o1, ins1, hm⟩, -, -⟩ | ⟨-, hs, -⟩
      · exact .inl (meets_mono (V.later u) hlt (by rw [hr0']; exact hm) (by rw [hr]; exact hj))
      · refine .inr ⟨hs, ?_⟩
        rcases (items_split (show items 0 _ = _ ++ x :: F'' by rw [← hF]; exact (L u).path.split.1)).2 with h0 | ⟨y, hy, hys, h0⟩
        · omega
        · obtain ⟨i', r', hi', hr', hd⟩ := done_rec V L (L u).path.split.1 hy
          obtain ⟨k1, j1, o1, ins1, hm⟩ := hd.shows hys
          have hr'' : (runs u)[i']? = some r' := by rw [he, e1, List.append_assoc, List.getElem?_append_left hi', hr']
          have := meets_mono (V.later u) (show i' < i by omega) (by rw [hr'']; exact hm) (by rw [hr]; exact hj)
          omega

/-- What one hears of a vote all have heard, and the world says it. -/
theorem votes (h : ownAt runs u i k' j = some (.meet (.meet c w full m) o ins)) : voteOf .ballot ins ≠ 0 ↔ (world runs c).hot w m = true := by
  rw [show ((world runs c).hot w m = true) = Voted runs c w m by unfold world; simp]
  refine ⟨fun hv => ⟨u, i, k', j, o, ins, h, hv⟩, fun ⟨u', i', k1, j', o', ins', h', hv⟩ => ?_⟩
  have : ins = ins' := funext fun p => Option.ext fun o => (V.met _ _ _ _ _ _ _ h p o).trans (V.met _ _ _ _ _ _ _ h' p o).symm
  rw [this]; exact hv

/-- **No meeting at time `N` that counts hears anything wrong**, if nothing before is wrong. -/
theorem meets_right {N : Nat} (hC : Clean runs P Q H F' c N) : ∀ (m : Nat) (u : Thread k) (x : Item) (r : Rec) (rs : List Rec) (F'' : List Item), u.1.val = c → Q u = r :: rs → F' u = x :: F'' → ¬Ok k u x r → ¬Tells x.act →
    clock (wp u) x.toEntry = N → x.m = m → ¬Counts runs H u (P u).length x r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t x r rs F'' hc hQ hF ho hnt hN hm hcnt
  subst hm hc
  obtain ⟨hr0, hrun⟩ := stop_rec V L hQ
  have hxp : x ∈ plan q runs t := by rw [(L t).path.split.1, hF]; simp
  have hE : Shape k q t.1 (wp t) (ln t) x.m x.act r := by
    have := (L t).ends
    rw [hQ, hF] at this
    cases this with
    | wrong h => exact h
    | untold h =>
      rcases hcnt with ⟨hR, -⟩ | ⟨ht, -⟩
      · exact (hR fun st hst o ins hm => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hst
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          exact (h.no_meet (i := i) (j := j) (by rw [hi]; exact hj)).elim).elim
      · exact (hnt ht).elim
  obtain ⟨hR, -, hs, -⟩ := (hE.parts ho).resolve_right fun h => hnt h.1
  replace hcnt := (hcnt.resolve_right fun h => hnt h.1).2
  have hw16 := V.set.wp_lt t
  have ih' : ∀ u : Thread k, u.1.val = t.1.val → wp u = wp t → ∀ x' r rs F'', Q u = r :: rs → F' u = x' :: F'' → ¬Ok k u x' r → x'.m < x.m ∨ x'.act.site = none ∧ x'.m ≤ x.m → ¬Counts runs H u (P u).length x' r := by
    intro u hu hwu x' r' rs' F2 hQ' hF' ho' hlt hcnt'
    have hsp : items 0 (prog k q t.1 (world runs t.1) (wp t) (ln u)) = (ts u).filterMap id ++ x' :: F2 := by
      rw [← hF', ← (L u).path.split.1]; unfold plan; rw [hu, hwu]
    -- the entry of the meeting is in the other lane's list too
    have hxm := meeting_at hs hxp
    rw [Nat.sub_zero, meets_prog (l' := ln u)] at hxm
    have hy := item_of_meet (m := 0) hxm
    rw [Nat.zero_add] at hy
    obtain ⟨hsp', -⟩ := items_split hsp
    by_cases hs' : x'.act.site.isSome
    · have hlt : x'.m < x.m := by rcases hlt with h | ⟨h, -⟩ <;> [exact h; (rw [h] at hs'; cases hs')]
      have hx'm := meeting_at hs' (show x' ∈ items 0 _ by rw [hsp]; simp)
      rw [Nat.sub_zero] at hx'm
      have hord : x'.toEntry.lt x.toEntry := by
        have := (asc (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln u) hw16).filter (fun e => e.act.site.isSome)
        rw [List.pairwise_iff_getElem] at this
        obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hx'm
        obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hxm
        have := this _ _ h1 h2 hlt
        rwa [e1, e2] at this
      have hle := clock_mono hw16 (of_items (show x' ∈ items 0 _ by rw [hsp]; simp)).1 (of_items hy).1 hord hs' hs
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact hC u x' r' rs' F2 hu hQ' hF' ho' (by rw [hwu, ← hN]; exact h) hcnt'
      · exact ih _ hlt u x' r' rs' F2 hu hQ' hF' ho' (by rintro (⟨_, e⟩ | e) <;> rw [e] at hs' <;> cases hs') (by rw [hwu, h, hN]) rfl hcnt'
    · have hle : x'.m ≤ x.m := by rcases hlt with h | ⟨-, h⟩ <;> omega
      have hE' : Shape k q u.1 (wp u) (ln u) x'.m x'.act r' ∨ Quiet r' := by
        have := (L u).ends
        rw [hQ', hF'] at this
        cases this with
        | wrong h => exact .inl h
        | untold h => exact .inr h
      have ht' : Tells x'.act := by
        rcases hcnt' with ⟨h1, h2⟩ | ⟨h, -⟩
        · rcases hE' with hE' | hq
          · exact ((hE'.parts ho').resolve_left fun h => hs' h.2.2.1).1
          · exact (h1 fun st hst o ins hm => by
              obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hst
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
              exact (hq.no_meet (i := i) (j := j) (by rw [hi]; exact hj)).elim).elim
        · exact h
      have hin : x.toEntry ∈ F2.map (·.toEntry) := by
        rw [hsp] at hy
        rcases List.mem_append.1 hy with hy | hy
        · have := items_lt hsp hy hs; simp only at this; omega
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact (hs' hs).elim
          · exact List.mem_map.2 ⟨_, hy, rfl⟩
      have := clock_lt hw16 hsp' ht' hin hs
      exact hC u x' r' rs' F2 hu hQ' hF' ho' (by rw [hwu, ← hN]; exact this) hcnt'
  -- an offer heard is the plan's
  have right {o' : Offer} {i j k' : Nat} {u : Thread k} {y : Offers} {p : Fin 32} (hh : ownAt runs u i k' j = some (.meet (.meet t.1 (wp t) full x.m) o' y)) (hl : ((k.prog d).env u).lane = p)
      (hp : (∃ (e : E) (k'' : Nat) (y : Ev Loc), H.ev e = .own u (u, i) k'' y) ∨ ∀ {t : Thread k} {i k' j : Nat} {z : Ev Loc}, ownAt runs t i k' j = some z → ∃ e', H.ev e' = .own t (t, i) k' z) :
      x.act.site = some o'.site ∧ ∀ v ∈ x.act.off (wp t) p, o'.arg = v := by
    obtain ⟨h1, h2, x', hx', hm', hs', ha'⟩ := offer V L ih' hh hp
    have hlu : p.val = ln u := by rw [← hl]; rfl
    unfold plan at hx'
    rw [h1, h2] at hx'
    obtain rfl := same_meet hxp hx' hs (by rw [hs']; rfl) hm'.symm
    rw [h2, ← hlu] at ha'
    exact ⟨hs', ha'⟩
  have ev {i j : Nat} {y : Ev Loc} (hy : (r.own[i]?).bind (·[j]?) = some y) : ownAt runs t (P t).length i j = some y := by simp [ownAt, hrun, hy]
  -- a vote went as the world says
  have hsays {ins : Offers} {o : Offer} {i j : Nat} (hm : (r.own[i]?).bind (·[j]?) = some (.meet (.meet t.1 (wp t) full x.m) o ins)) : x.act.Says ins := by
    cases hxa : x.act with
    | vote p f => rw [vote_hot hw16 hxp hxa]; exact votes V L (ev hm)
    | _ => trivial
  rcases hcnt with ⟨hb, hall⟩ | ⟨b, j, sem, v, hb⟩
  · have fine {ins : Offers} {o : Offer} {i j : Nat} (hm : (r.own[i]?).bind (·[j]?) = some (.meet (.meet t.1 (wp t) full x.m) o ins)) : Fine (wp t) x.act ins := ⟨fun q o' hq => by
      obtain ⟨u, i', k1, j', y, hu, hlq⟩ := (V.met _ _ _ _ _ _ _ (ev hm) q o').1 hq
      exact right hu hlq (.inr hall), hsays hm⟩
    cases hE with
    | plain hs => rw [Bad, hs] at hb; cases hb.1
    | bad hs ha hn => exact hn (fine (i := 0) (j := 0) rfl)
    | met => exact hb.2 _ (.head _) _ (.tail _ (.head _))
    | tcBad hs' e hn => exact hn (fine (i := 1) (j := 0) rfl)
    | tc => exact hb.2 _ (.tail _ (.head _)) _ (.tail _ (.head _))
  · refine hR fun st hst o ins hm => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j', hj⟩ := List.mem_iff_getElem?.1 hm
    have hm' : (r.own[i]?).bind (·[j']?) = some (.meet (.meet t.1 (wp t) full x.m) o ins) := by rw [hi]; exact hj
    refine ⟨fun p => ?_, hsays hm'⟩
    obtain ⟨_, _, _, u, hlu, a, ⟨i', k1, _, _, ha, j', o', y, ho'⟩, -⟩ := Warp.lane_joined (.unpaired V.set.dec.paired) V.later V.he (fun ha hlt hw => V.back ha (.inr ⟨rfl, hlt⟩) hw) V.ha (V.set.peers t ▸ hb) (V.set.lanes t ▸ full_names p) (full_names p)
    exact ⟨o', (V.met _ _ _ _ _ _ _ (ev hm') p o').2 ⟨u, i', k1, j', y, ho', hlu⟩, right ho' hlu (.inl ⟨a, _, _, ha⟩)⟩
end

end Lachesis.FA4Causal
