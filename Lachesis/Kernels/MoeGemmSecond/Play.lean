import Kernels.MoeGemmSecond.Truth
import Kernels.MoeGemmSecond.Asc

/-! # What the events of an execution are

`Play` holds the threads' paths on their plans in an execution, whole or as far as it is done. An event of it is a planned record's, one of a read of the host's bytes, a failure, or the arrival at a meeting whose wait is not over.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

structure Play (k : KLaunch) (d : KDecoded) (pre runs : Thread k → List Rec) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (z : Thread k → State) : Prop where
  V : View k d pre runs H
  L : ∀ t, Lane k d pre runs t (P t) (Q t) (ts t) (F' t) (z t)

theorem View.play {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} (V : View k d pre runs H) : ∃ P Q ts F' z, Play k d pre runs H P Q ts F' z := by
  choose P Q ts F' z L using V.lanes
  exact ⟨P, Q, ts, F', z, V, L⟩

/-- Record `r`, the `i`-th of thread `t`, is entry `x`'s. -/
structure Seen (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (t : Thread k) (i : Nat) (x : Entry) (r : Rec) : Prop where
  tag : (ts t)[i]? = some (some x)
  rec_ : (P t)[i]? = some r
  is : Is k d t x r
  ok : Ok k t x r
  mem : x ∈ plan t

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (W : Play k d pre runs H P Q ts F' z) {t : Thread k} {i i' j k' : Nat} {x x' : Entry} {r r' : Rec} {e e' : E} {y : Ev Loc}
include W

theorem set : Setup k d := W.V.set
theorem he : (k.prog d).ExecutesUpTo runs H := W.V.he
theorem ha : H.Admitted := W.V.ha

theorem in_runs (h : (P t)[i]? = some r) : (runs t)[i]? = some r := by
  obtain ⟨tl, he, -⟩ := (W.L t).tail
  have hl := (List.getElem?_eq_some_iff.1 h).1
  rw [he, (W.L t).eq, List.append_assoc, List.getElem?_append_left hl, h]

/-- What a record on the path is. -/
theorem on_path (h : (P t)[i]? = some r) : ((ts t)[i]? = some none ∧ Quiet k r) ∨ ∃ x, Seen k d runs P ts t i x r := by
  rcases (W.L t).path.at h with ⟨h1, h2, -⟩ | ⟨x, h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨x, h2, h, h3, h4, h1⟩

/-- An event that is no planned record's, nor quiet, nor a failure: an arrival at a meeting whose wait is not over. -/
def Half (k : KLaunch) (d : KDecoded) (P : Thread k → List Rec) (F' : Thread k → List Entry) (t : Thread k) (i : Nat) (r : Rec) (y : Ev Loc) : Prop :=
  i = (P t).length ∧ ∃ x F'', F' t = x :: F'' ∧ Looks k d t x r ∧ x.act.site.isSome ∧
    (y = .issue .tcLd ∨ (∃ o ins, y = .meet (.meet t.1 (wp t) full x.m) o ins) ∨ ∃ v, y = .acc ⟨[.meet t.1 (wp t) full x.m], .rmw (if x.act.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩)

/-- **What a thread's event is.** -/
theorem own (hev : H.ev e = .own t (t, i) k' y) : ∃ (r : Rec) (j : Nat), (runs t)[i]? = some r ∧ (r.own[k']?).bind (·[j]?) = some y ∧ ((P t)[i]? = some r ∨ r = .fail ⟨[], []⟩ ∨ Half k d P F' t i r y) := by
  obtain ⟨name, -, -, hn, -⟩ := W.V.he
  obtain ⟨n, j, h1, -, hj0⟩ := Prog.own_name hn hev
  cases h1
  obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 hj0
  clear hj0
  refine ⟨r, j, hr, hj, ?_⟩
  by_cases h1 : i < (P t).length
  · refine .inl ?_
    have : (P t)[i]? = some (P t)[i] := List.getElem?_eq_getElem h1
    rw [W.in_runs this] at hr; rw [this]; exact hr
  right
  obtain ⟨tl, he, ht⟩ := (W.L t).tail
  have e1 := (W.L t).eq
  have pre_ {r' : Rec} {i : Nat} (hr : (pre t)[i]? = some r') : (runs t)[i]? = some r' := by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr]
  have out : pre t = P t → tl = [] → False := fun h h' => by
    rw [he, h', List.append_nil, h] at hr
    exact h1 (List.getElem?_eq_some_iff.1 hr).1
  -- the events of the record just past the path that come before this one
  have hin {r0 : Rec} (hr0 : (runs t)[(P t).length]? = some r0) {k1 j1 : Nat} {y : Ev Loc} (hlt : (P t).length < i ∨ (P t).length = i ∧ k1 < k') (hy : (r0.own[k1]?).bind (·[j1]?) = some y) : ∃ e, H.ev e = .own t (t, (P t).length) k1 y :=
    W.V.back hev hlt (j := j1) (by simp [ownAt, hr0, hy])
  have hE := (W.L t).ends
  have T := truth W.V W.L
  generalize hQ : Q t = q at hE
  generalize hF : F' t = f at hE
  rw [hQ] at e1
  cases hE with
  | live hv =>
    rw [List.append_nil] at e1
    rcases (W.L t).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · obtain ⟨_, _, hv⟩ := hv; exact (hn.2 _ _ hv).elim
  | over hx =>
    rw [List.append_nil] at e1
    rcases (W.L t).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · exact (hn.1 hx).elim
  | doomed hs hd =>
    rw [List.append_nil] at e1
    rcases (W.L t).clean e1 ht with ht | ⟨hn, hl⟩
    · exact (out e1 ht).elim
    · have := hs hn tl hl
      rw [he, e1, List.getElem?_append_right (by omega)] at hr
      exact .inl (this r (List.mem_of_getElem? hr))
  | @untold r0 rs _ hq ho' =>
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    refine (ho' fun st hst fp v hm hfix a hi => ?_).elim
    have hread : ∃ (e : E) (k1 : Nat), H.ev e = .own t (t, (P t).length) k1 (.acc ⟨fp, .read .weak .ret v⟩) := by
      obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
      obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
      by_cases hi : i = (P t).length
      · subst hi
        rw [pre_ hr0] at hr; cases hr
        obtain ⟨-, h | ⟨y', h, hy'⟩⟩ := hq
        · simp [h] at hj
        · rw [h] at hj hk
          rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
          rcases k1 with _ | k1 <;> simp at hk
          subst hk hj
          obtain rfl := List.mem_singleton.1 hm
          exact ⟨e, 0, hev⟩
      · obtain ⟨e, he⟩ := hin (pre_ hr0) (k1 := k1) (j1 := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (.inl (by omega)) (by simp [hk, hj1])
        exact ⟨e, _, he⟩
    obtain ⟨e, _, hev⟩ := hread
    exact W.V.heard hev hfix hi
  | @wrong x r0 rs F'' hx ho' hb =>
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    have hT := T _ t x r0 rs F'' hQ hF ho' rfl
    -- what is past the wait counts
    have hw {i1 j2 : Nat} {sem : Strength Rd} {v : Val} (hlt : (P t).length < i ∨ (P t).length = i ∧ i1 < k') (h : (r0.own[i1]?).bind (·[j2]?) = some (.acc ⟨[.meet t.1 (wp t) full x.m], .read sem (.wait (.reached 32)) v⟩)) : False := by
      obtain ⟨e, he⟩ := hin (pre_ hr0) hlt h
      exact hT (.inr ⟨e, i1, sem, v, he⟩)
    have failed (hb' : Bad x.act r0) {e : E} {t' : Thread k} {r1 : Thread k × Nat} {k1 : Nat} (h : H.ev e = .own t' r1 k1 .fail) : False :=
      W.V.all.elim (fun ha => ha _ _ _ _ h) fun ha => hT (.inl ⟨hb', ha⟩)
    obtain ⟨-, hs, hc⟩ := hx.parts ho'
    by_cases hi : i = (P t).length
    · subst hi
      rw [pre_ hr0] at hr; cases hr
      refine .inr ⟨rfl, x, F'', hF, hx, hs, ?_⟩
      cases hx with
      | plain h => rw [h] at hs; cases hs
      | bad =>
        rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hj <;> subst hj
        · exact .inr (.inl ⟨_, _, rfl⟩)
        · exact (failed ⟨hs, by simp⟩ hev).elim
      | met =>
        rcases k' with _ | _ | k'
        · rcases j with _ | _ | j <;> simp [met] at hj
          · subst hj; exact .inr (.inl ⟨_, _, rfl⟩)
          · subst hj; exact .inr (.inr ⟨_, by first | rfl | (rw [‹x.act = _›]; rfl)⟩)
        · rcases j with _ | j <;> simp [met] at hj
          subst hj; exact (hT (.inr ⟨e, _, _, _, hev⟩)).elim
        · exact (hw (i1 := 1) (j2 := 0) (.inr ⟨rfl, by omega⟩) rfl).elim
      | tcldBad =>
        rcases k' with _ | _ | _ | k' <;> rcases j with _ | j <;> simp at hj <;> subst hj
        · exact .inl rfl
        · exact .inr (.inl ⟨_, _, rfl⟩)
        · exact (failed ⟨hs, by simp⟩ hev).elim
      | tcld =>
        rcases k' with _ | _ | _ | k'
        · rcases j with _ | j <;> simp at hj
          subst hj; exact .inl rfl
        · rcases j with _ | _ | j <;> simp [met] at hj
          · subst hj; exact .inr (.inl ⟨_, _, rfl⟩)
          · subst hj; exact .inr (.inr ⟨_, by first | rfl | (rw [‹x.act = _›]; rfl)⟩)
        · rcases j with _ | j <;> simp [met] at hj
          subst hj; exact (hT (.inr ⟨e, _, _, _, hev⟩)).elim
        · exact (hw (i1 := 2) (j2 := 0) (.inr ⟨rfl, by omega⟩) rfl).elim
    · exfalso
      rcases hc with hb' | ⟨i1, j2, sem, v, h⟩
      · rcases W.V.all with ha | ha
        · obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hb hb')
          obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
          obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
          obtain ⟨e, hev⟩ := hin (pre_ hr0) (.inl (by omega)) (k1 := k1) (j1 := j1) (y := .fail) (by simp [hk, hj1])
          exact (ha _ _ _ _ hev).elim
        · exact hT (.inl ⟨hb', ha⟩)
      · exact hw (.inl (by omega)) h

/-- **What an asynchronous event is.** -/
theorem unit {i0 : E} {b : Access Loc E .unit} (hev : H.ev e = .unit i0 b) : ∃ (t : Thread k) (n u j : Nat) (c : AsyncOp) (r : Rec) (b0 : Access Loc Nat .unit), H.ev i0 = .own t (t, n) 0 (.issue c) ∧ (runs t)[n]? = some r ∧
    (r.own[0]?).bind (·[u]?) = some (.issue c) ∧ (r.unit[u]?).bind (·[j]?) = some b0 ∧ (∃ name : E → Name (Thread k) Loc, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩ ∧ name e = .unit t n u j ∧ name i0 = .own t n 0 u ∧ Function.Injective name ∧ ∀ e, (k.prog d).evAt runs (name e) = some ((H.ev e).mapE name)) ∧
    ((P t)[n]? = some r ∨ Half k d P F' t n r (.issue .tcLd) ∧ c = .tcLd) := by
  obtain ⟨name, inj, -, hn, -⟩ := W.V.he
  obtain ⟨t, n, u, j, r, b0, h1, h2, h3, h4, h5⟩ := Prog.unit_name hn hev
  obtain ⟨y0, hy0⟩ : ∃ y0, ownAt runs t n 0 u = some y0 := by
    have h := hn i0
    rw [h4] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, -⟩ := h
    exact ⟨x, hx⟩
  have hev0 := Prog.ev_own hn h4 hy0
  have hy1 : (r.own[0]?).bind (·[u]?) = some y0 := by simpa [ownAt, h2] using hy0
  suffices h : ∃ c, y0 = .issue c ∧ ((P t)[n]? = some r ∨ Half k d P F' t n r (.issue .tcLd) ∧ c = .tcLd) by
    obtain ⟨c, rfl, h⟩ := h
    exact ⟨t, n, u, j, c, r, b0, hev0, h2, hy1, h3, ⟨name, h5, h1, h4, inj, hn⟩, h⟩
  obtain ⟨r', j', hr', -, h⟩ := W.own hev0
  rw [h2] at hr'; cases hr'
  have ne : r.unit ≠ [] := fun h => by simp [h] at h3
  have hu : u < r.unit.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at h3; cases h3
  rcases h with h | rfl | h
  · refine (W.on_path h).elim (fun h => (ne h.2.1).elim) fun ⟨x, hs⟩ => ?_
    have hd := hs.is
    unfold Is at hd
    generalize x.act = a at hd
    cases hd <;> try exact (ne rfl).elim
    case cp us hl hq =>
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hy1
      obtain ⟨_, _, rfl⟩ := hy1; exact ⟨_, rfl, .inl h⟩
    all_goals
      rcases u with _ | _ | u <;> simp at hu hy1 <;> exact ⟨_, hy1.symm, .inl h⟩
  · exact (ne rfl).elim
  · obtain ⟨hl, x, F'', h6, hx, hs, h7⟩ := h
    have h8 : y0 = .issue .tcLd := by
      cases hx with
      | plain h => rw [h] at hs; cases hs
      | bad => exact (ne rfl).elim
      | met => exact (ne rfl).elim
      | tcldBad => rcases u with _ | u <;> simp at hy1; exact hy1.symm
      | tcld => rcases u with _ | u <;> simp at hy1; exact hy1.symm
    exact ⟨_, h8, .inr ⟨⟨hl, x, F'', h6, hx, hs, .inl rfl⟩, rfl⟩⟩

/-! ## Order in a thread -/

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Seen.key_lt (hs : Seen k d runs P ts t i x r) (hs' : Seen k d runs P ts t i' x' r') (hw : wp t < 8) (hp : (P t).length = (ts t).length) {F : List Entry} (hf : plan t = (ts t).filterMap id ++ F) :
    i < i' ↔ x.key (past k t.1) < x'.key (past k t.1) := by
  have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw).1
  unfold plan at hf
  rw [hf] at hsp
  have hsp := (List.pairwise_append.1 hsp).1
  have mono : ∀ {l : List (Option Entry)}, (l.filterMap id).Pairwise (fun x y => x.key (past k t.1) < y.key (past k t.1)) → ∀ {i i' : Nat} {x x' : Entry}, l[i]? = some (some x) → l[i']? = some (some x') → i < i' → x.key (past k t.1) < x'.key (past k t.1) := by
    intro l
    induction l with
    | nil => intro _ i i' x x' h; simp at h
    | cons y l ih =>
      intro h i i' x x' h1 h2 hlt
      obtain ⟨i', rfl⟩ : ∃ q, i' = q + 1 := ⟨i' - 1, by omega⟩
      rw [List.getElem?_cons_succ] at h2
      cases y with
      | none =>
        cases i with
        | zero => cases h1
        | succ i => exact ih h (by simpa using h1) h2 (by omega)
      | some y =>
        have h := List.pairwise_cons.1 h
        cases i with
        | zero =>
          cases h1
          exact h.1 x' (List.mem_filterMap.2 ⟨some x', List.mem_of_getElem? h2, rfl⟩)
        | succ i => exact ih h.2 (by simpa using h1) h2 (by omega)
  refine ⟨mono hsp hs.tag hs'.tag, fun h => ?_⟩
  by_contra hn
  rcases Nat.lt_or_ge i' i with h' | h'
  · have := mono hsp hs'.tag hs.tag h'; omega
  · obtain rfl : i = i' := by omega
    have := hs.tag.symm.trans hs'.tag
    cases this; exact Nat.lt_irrefl _ h

theorem wp_lt (t : Thread k) : wp t < 8 := by have := t.2.isLt; have := W.set.nthreads; change t.2.val / 32 < 8; omega

/-- Records come in the order of their entries. -/
theorem lt_iff (hs : Seen k d runs P ts t i x r) (hs' : Seen k d runs P ts t i' x' r') : i < i' ↔ x.key (past k t.1) < x'.key (past k t.1) :=
  hs.key_lt hs' (W.wp_lt t) (W.L t).path.split.2.symm (W.L t).path.split.1

/-- One entry has one record. -/
theorem once (hs : Seen k d runs P ts t i x r) (hs' : Seen k d runs P ts t i' x' r') (h : x.key (past k t.1) = x'.key (past k t.1)) : i = i' ∧ x = x' ∧ r = r' := by
  have a := W.lt_iff hs hs'; have b := W.lt_iff hs' hs
  obtain rfl : i = i' := by omega
  have := hs.tag.symm.trans hs'.tag
  have h2 := hs.rec_.symm.trans hs'.rec_
  cases this; cases h2; exact ⟨rfl, rfl, rfl⟩

/-- An entry before one that has its record has its own. -/
theorem past_ (hs : Seen k d runs P ts t i x r) (hx : x' ∈ plan t) (hlt : x'.key (past k t.1) < x.key (past k t.1)) : ∃ i' r', i' < i ∧ Seen k d runs P ts t i' x' r' := by
  have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (W.wp_lt t)).1
  have hf := (W.L t).path.split
  have hx' := hx
  unfold plan at hf hx
  rw [hf.1] at hsp hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hx
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
    have hl : i' < (P t).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
    rcases (W.L t).path.at (List.getElem?_eq_getElem hl) with ⟨h1, -⟩ | ⟨y, -, h2, h3, h4⟩
    · rw [hi'] at h1; cases h1
    · rw [hi'] at h2; cases h2
      have hs' : Seen k d runs P ts t i' x' (P t)[i'] := ⟨hi', List.getElem?_eq_getElem hl, h3, h4, hx'⟩
      exact ⟨i', _, (W.lt_iff hs' hs).2 hlt, hs'⟩
  · have := (List.pairwise_append.1 hsp).2.2 x (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hs.tag, rfl⟩) x' hx
    omega

/-- All events of a record before one that has an event are there. -/
theorem there (hs : Seen k d runs P ts t i x r) (hev : H.ev e = .own t (t, i') k' y) {k1 j1 : Nat} {y1 : Ev Loc} (hlt : i < i' ∨ i = i' ∧ k1 < k') (hy : (r.own[k1]?).bind (·[j1]?) = some y1) : ∃ e1, H.ev e1 = .own t (t, i) k1 y1 :=
  W.V.back hev hlt (by simp only [ownAt, W.in_runs hs.rec_, Option.bind_some]; exact hy)

theorem po {k1 : Nat} {y1 : Ev Loc} (hev : H.ev e = .own t (t, i) k' y) (hev' : H.ev e' = .own t (t, i') k1 y1) (h : i < i' ∨ i = i' ∧ k' < k1) : H.po e e' := by
  obtain ⟨_, _, _, _, hro, -⟩ := id W.he
  exact Prog.po_own hro hev hev' h
end Play
end Lachesis.MoeGemmSecond
