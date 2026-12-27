import Kernels.GemmListener.BuildTruth

/-! # What each event of an execution is, and who a returned wait has heard

Whatever a thread was told, its events stand in records of its own list, but for the arrival at a meeting that is not over; and whoever comes back from the cluster's barrier has heard all threads of the cluster.
-/

namespace Lachesis.GemmListener
open Front Flow Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

theorem same_none (T : Track k d runs st a N) : Same T H fun _ _ => False := ⟨fun h => h.elim, fun h => h.elim⟩

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {S : Nat → Nat → Prop} {t u : Thread k} {i i' j n m : Nat} {x y : Entry} {r : Rec} {e : E} {z : Ev Loc}
include V hh

/-- A thread that has done with a meeting has not stopped there. -/
theorem not_over (h : T.Came t i x) (hv : x.v = 0) (hs : x.act.isMeet = true) (hr : (runs t)[i]? = some r) {arg : Nat} {ins : Offers} (hl : Looks k t.1 (wp t) x.m x.i x.act (T.told t i) r arg ins) (hn : ¬Right (wp t) x.i x.act ins) :
    ¬Over runs H t i x.m := fun hO => by
  have hsd := truth V hh (same_none T) (x.m + 1) t i x h hs (Nat.lt_succ_self _) (.inl hv) hr hl hO
  obtain ⟨j0, hj0⟩ := hl.there
  rcases hl.waits with ⟨jb, s, v, h1⟩ | ⟨-, h1⟩
  · have : ∃ (b : E) (jb : Nat) (s : Strength Rd) (v : Val), H.ev b = .own t (t, i) jb (.acc ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) := by
      rcases hO with ⟨b, h⟩ | h
      · exact ⟨b, h⟩
      · obtain ⟨b, hb⟩ := h (t := t) (i := i) (j := jb) (n := 0) (by simp only [ownAt, hr, Option.bind_some]; exact h1); exact ⟨b, _, _, _, hb⟩
    obtain ⟨b, _, _, _, hb⟩ := this
    exact hn (hsd.right (Over.all_ V (by simp only [ownAt, hr, Option.bind_some]; exact hj0) hb) hv)
  · exact hsd.fine hs hl.agr h1

/-- **An event is in a record of its thread's list, or is of a meeting of the opening that is not over.** -/
theorem inside (hev : H.ev e = .own t (t, i) j z) : i < (T.P t).length ∨ i = (T.P t).length ∧ ∃ (x : Entry) (r : Rec) (n : Nat), T.Came t i x ∧ x.v = 0 ∧ x.act.isMeet = true ∧ (runs t)[i]? = some r ∧ (r.own[j]?).bind (·[n]?) = some z ∧ Begun t.1 (wp t) x.m x.act.ord r ∧
    ((∃ o ins, z = .meet (.meet t.1 (wp t) full x.m) o ins) ∨ ∃ v, z = .acc ⟨[.meet t.1 (wp t) full x.m], .rmw (if x.act.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩) := by
  obtain ⟨i1, n, r, h1, hr, hz⟩ := V.he.own_at hev
  cases h1
  by_cases hlt : i < (T.P t).length
  · exact .inl hlt
  right
  cases hQ : T.Q t with
  | nil =>
    have := (List.getElem?_eq_some_iff.1 hr).1
    rw [T.eq t, hQ, List.append_nil] at this; exact absurd this hlt
  | cons r0 post =>
    have hr0 : (runs t)[(T.P t).length]? = some r0 := by rw [T.eq t, hQ]; simp
    have hf : Nears runs H t i := .of hev
    -- all events of the record that stops the list, up to a wait
    have all_ (h0 : ∀ (j' n' : Nat) (y : Ev Loc), (r0.own[j']?).bind (·[n']?) = some y → j' = 0 ∧ ∀ b, y = .acc b → b.op.blocks = false) {j' n' : Nat} {y : Ev Loc} (h : (r0.own[j']?).bind (·[n']?) = some y) : ∃ e, H.ev e = .own t (t, (T.P t).length) j' y := by
      by_cases he : i = (T.P t).length
      · subst he
        rw [hr] at hr0; cases hr0
        obtain ⟨rfl, -⟩ := h0 _ _ _ hz
        obtain ⟨rfl, h2⟩ := h0 _ _ _ h
        exact V.beside hev (by simp only [ownAt, hr, Option.bind_some]; exact h) h2
      · exact V.there hf (by omega) hr0 h
    rcases Track.halts V hQ with ⟨h, hn⟩ | ⟨y, hy, hy0, hys, hbg, arg, ins', hl, hn⟩ | ⟨v, s, w, h, hn, rfl⟩
    · refine (hn (V.heard h fun h1 => all_ (fun j' n' y h2 => ?_) h1)).elim
      obtain ⟨-, h3 | ⟨st0, h3, h4⟩⟩ := h
      · simp [h3] at h2
      · rw [h3] at h2
        rcases j' with _ | j' <;> simp at h2
        refine ⟨rfl, fun b hb => ?_⟩
        have := h4 _ (List.mem_of_getElem? h2)
        subst hb; unfold QuietEv at this; split at this
        · rename_i heq; cases heq; rfl
        · rename_i heq; cases heq
        · exact this.elim
    · have hno := not_over V hh hy hy0 hys hr0 hl hn
      by_cases he : i = (T.P t).length
      · subst he
        rw [hr] at hr0; cases hr0
        refine ⟨rfl, y, r, n, hy, hy0, hys, hr, hz, hbg, ?_⟩
        rcases hbg.2 with ⟨o, ins, u, v, rest, h⟩ | ⟨o, ins, h⟩
        · rw [h] at hz
          have hw : ownAt runs t (T.P t).length 1 0 = some (.acc ⟨[.meet t.1 (wp t) full y.m], .read (if y.act.ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩) := by simp [ownAt, hr, h]
          rcases j with _ | _ | j
          · rcases n with _ | _ | n <;> simp at hz <;> subst hz
            · exact .inl ⟨_, _, rfl⟩
            · exact .inr ⟨_, rfl⟩
          · rcases n with _ | n <;> simp at hz; subst hz
            exact (hno (.inl ⟨e, _, _, _, hev⟩)).elim
          · obtain ⟨b, hb⟩ := V.back hev (.inr ⟨rfl, by omega⟩) hw
            exact (hno (.inl ⟨b, _, _, _, hb⟩)).elim
        · rw [h] at hz
          rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hz <;> subst hz
          · exact .inl ⟨_, _, rfl⟩
          · exact (hno (.inr (V.all.resolve_left fun h => h _ _ _ _ hev))).elim
      · exact (hno (hl.over V hf (by omega) hr0)).elim
    · obtain ⟨e, he⟩ := all_ (fun j' n' y h2 => by rcases j' with _ | j' <;> rcases n' with _ | n' <;> simp at h2; subst h2; exact ⟨rfl, fun b hb => by cases hb; rfl⟩) (j' := 0) (n' := 0) rfl
      exact (hn (hh h ⟨e, _, _, he⟩)).elim

/-! ## What an access is -/

/-- A place that no barrier of the block or the cluster, and no shared memory, is at. -/
def Else (l : Loc) : Prop := (∃ c w m, l = .meet c w full m) ∨ (∃ c r q, l = .cell c r q) ∨ (∃ c n, l = .alloc c n) ∨ (∃ i o, l = .heap i o) ∨ ∃ j, l = .byte par.name none j

/-- **What an access of a thread's own is**: its entry's action's, or of no matter. -/
theorem touch {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) j (.acc b)) : (∃ x m, T.tag t i = some x ∧ x.m = m + (T.told t i).slip ∧ Acc k d t.1 (wp t) (ln t) m x.act b) ∨ ∀ l ∈ b.fp, Else l := by
  rcases inside (T := T) V hh hev with hlt | ⟨rfl, x, r, n, -, -, -, -, -, -, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  · obtain ⟨i1, n, r, h1, hr, hz⟩ := V.he.own_at hev
    cases h1
    obtain ⟨st0, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    have astray {r : Rec} (h : Astray r) (h1 : st0 ∈ r.own) : ∀ l ∈ b.fp, Else l := by
      rcases h with rfl | ⟨fp, v, rfl, -, h⟩
      · simp [StepOut.fail] at h1; subst h1; simp at h2
      · simp at h1; subst h1; simp at h2; subst h2
        exact fun l hl => .inr (.inr (.inr (.inl (h l hl))))
    rcases Track.at_ hlt hr with ⟨-, ⟨h, -⟩ | ⟨_, _, _, _, h⟩⟩ | ⟨x, F2, ht, -, -, hm⟩
    · right
      obtain ⟨-, h3 | ⟨st1, h3, h4⟩⟩ := h
      · rw [h3] at h1; cases h1
      · rw [h3] at h1; obtain rfl := List.mem_singleton.1 h1
        have := h4 _ h2
        unfold QuietEv at this; split at this
        · rename_i heq; cases heq
          intro l hl
          rcases this.2 with h | h
          · exact .inr (.inr (.inr (.inr (h l hl))))
          · exact .inr (.inr (.inr (.inl (h l hl).1)))
        · rename_i heq; cases heq
        · exact this.elim
    · exact .inr (astray h h1)
    · cases hm with
      | stray _ h _ => exact .inr (astray h h1)
      | did hmm hd _ _ =>
        rcases hd.plain with ⟨q1, q1', h0, hd⟩ | hL
        · exact .inl ⟨x, _, ht, hmm, hd.acc h0 h1 h2⟩
        · right
          intro l hl
          rcases hL.1 _ h1 _ h2 with ⟨b', e, h⟩ | ⟨_, _, e⟩ | e | e | ⟨_, _, _, e⟩ <;> cases e
          rcases h l hl with h | ⟨_, _, h⟩ | h
          · exact .inl ⟨_, _, _, h⟩
          · exact .inr (.inl ⟨_, _, _, h⟩)
          · exact .inr (.inr (.inl ⟨_, _, h⟩))
  · cases h
  · cases h
    exact .inr fun l hl => .inl ⟨_, _, _, List.mem_singleton.1 hl⟩

/-- **What a unit's access is**: its entry's action's, or it writes nothing but cells of Tensor Memory. In any case it is at bytes or cells. -/
theorem touch_unit {i0 : E} {b : Access Loc E .unit} (hev : H.ev e = .unit i0 b) : (∀ l ∈ b.fp, Datum l) ∧ ∃ (t : Thread k) (i : Nat) (x : Entry) (y : Ev Loc), H.ev i0 = .own t (t, i) 0 y ∧ T.tag t i = some x ∧
    ((∃ (o : AsyncOp) (r : Rec) (u n : Nat) (b0 : Access Loc Nat .unit) (name : E → Name (Thread k) Loc), y = .issue o ∧ (runs t)[i]? = some r ∧ (r.own[0]?).bind (·[u]?) = some (.issue o) ∧ (r.unit[u]?).bind (·[n]?) = some b0 ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i u)⟩ ∧
        name i0 = .own t i 0 u ∧ name e = .unit t i u n ∧ Function.Injective name ∧ (∀ e, (k.prog d).evAt runs (name e) = some ((H.ev e).mapE name)) ∧ UAcc k d t.1 (ln t) x.act b0) ∨ (T.told t i).ptr ≠ 0 ∧ (b.op.writes = true → ∀ l ∈ b.fp, ∃ c r q, l = .cell c r q)) := by
  refine ⟨V.set.unit_plain V.later V.he hev, ?_⟩
  obtain ⟨name, inj, -, hn, -⟩ := id V.he
  obtain ⟨t, i, u, n, r, b0, h1, h2, h3, h4, h5⟩ := Prog.unit_name hn hev
  obtain ⟨y0, hy0⟩ : ∃ y0, ownAt runs t i 0 u = some y0 := by
    have h := hn i0
    rw [h4] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, -⟩ := h
    exact ⟨x, hx⟩
  have hev0 := Prog.ev_own hn h4 hy0
  have hy1 : (r.own[0]?).bind (·[u]?) = some y0 := by simpa [ownAt, h2] using hy0
  have ne : r.unit ≠ [] := fun h => by simp [h] at h3
  have hlt : i < (T.P t).length := by
    rcases inside (T := T) V hh hev0 with hlt | ⟨-, x, r', n, -, -, -, hr', -, ⟨h, -⟩, -⟩
    · exact hlt
    · rw [h2] at hr'; cases hr'; exact (ne h).elim
  rcases Track.at_ hlt h2 with ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨_, _, _, _, h⟩⟩ | ⟨x, F2, ht, -, -, hm⟩
  · exact (ne h).elim
  · rcases h with rfl | ⟨_, _, rfl, -⟩ <;> exact (ne rfl).elim
  · cases hm with
    | stray _ h _ => rcases h with rfl | ⟨_, _, rfl, -⟩ <;> exact (ne rfl).elim
    | did hmm hd _ _ =>
      rcases (em ((T.told t i).ptr = 0)).elim (fun h => .inl ⟨_, _, h, hd⟩) fun h => hd.plain.imp_right (And.intro h) with ⟨q1, q1', h0, hd⟩ | ⟨hp, hL⟩
      · obtain ⟨g1, ⟨o, g2⟩, -⟩ := hd.unit h0 h3
        rw [hy1] at g2; cases g2
        exact ⟨t, i, x, _, hev0, ht, .inl ⟨o, r, u, n, b0, name, rfl, h2, hy1, h3, h5, h4, h1, inj, hn, g1⟩⟩
      · obtain ⟨us, hus, hb⟩ := Warp.bind_getElem_mem h3
        refine ⟨t, i, x, _, hev0, ht, .inr ⟨hp, fun hw l hl => ?_⟩⟩
        have h6 := congrArg Access.fp h5
        have h7 := congrArg (fun a => Op.writes a.op) h5
        simp only [Warp.writes_mapR] at h6 h7
        exact hL.2 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) (h7 ▸ hw) l (h6 ▸ hl)
end
end Lachesis.GemmListener
