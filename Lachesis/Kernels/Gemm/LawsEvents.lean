import Kernels.Gemm.LawsHits

/-! # The events at a barrier -/

namespace Lachesis.Gemm
open Front

variable {k : KLaunch} {d : KDecoded}

theorem meet_word {c w m : Nat} : ¬InWord (.meet c w full m) := not_word_of (fun c p h => by rw [sm_eq] at h; cases h) (fun _ _ h => nomatch h)
theorem byte_word {n : String} {j : Nat} : ¬InWord (.byte n none j) := not_word_of (fun c p h => by rw [sm_eq] at h; exact nomatch (Loc.byte.inj h).2.1) (fun _ _ h => nomatch h)

theorem Stand.far {c w l W V : Nat} {x : Entry} (h : Stand k c w l W V x) : x.act.Far := by
  unfold Stand at h; unfold Act.Far
  split at h <;> simp_all

/-- Two accesses of an action's units at one barrier are the same one. -/
theorem Sig.inj (S : Setup k d) {c w l W V : Nat} (hc : c < k.nctas) {x : Entry} (hx : Stand k c w l W V x) {u n u' n' : Nat} {b b' : Access Loc Nat .unit} (h : Sig k c x.act u n b) (h' : Sig k c x.act u' n' b') (hb : b.fp = b'.fp) : u = u' ∧ n = n' := by
  have inj {r r' o o' : Nat} (hr : r < 4) (hr' : r' < 4) (h : mb (bl k c r) o = mb (bl k c r') o') : r = r' := by
    rw [← S.rk_bl hc hr, ← S.rk_bl hc hr', (mb_inj h).1]
  have hk := S.rk_lt c
  have one {ds : List Nat} {u u' r : Nat} (hd : ds.Nodup) (h1 : ds[u]? = some r) (h2 : ds[u']? = some r) : u = u' :=
    (hd.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1).1 (h1.trans h2.symm)
  have lt {ds : List Nat} {u r : Nat} (hd : ∀ r ∈ ds, r < 4) (h : ds[u]? = some r) : r < 4 := hd r (List.mem_of_getElem? h)
  unfold Stand at hx
  generalize x.act = a at *
  cases h with
  | ask hr => cases h' with | ask hr' => exact ⟨inj hr hr' hb, rfl⟩
  | @load ds u r o o' a x y z v hr =>
    cases h' with
    | @load _ _ r' _ _ _ _ _ _ _ hr' =>
      refine ⟨?_, rfl⟩
      obtain ⟨-, -, -, -, -, h⟩ := hx
      have h1 : ds = [rk k c + 1] ∧ rk k c % 2 = 0 ∨ ds = [0, 2] ∨ ds = [mate (rk k c)] := by
        unfold rowTo at h
        by_cases h2 : rk k c % 2 = 0 <;> simp only [h2, ↓reduceIte] at h <;> tauto
      rcases h1 with ⟨rfl, h2⟩ | rfl | rfl
      · rcases u with _ | u <;> rcases u' with _ | u' <;> simp at hr hr' ⊢
      · have e : r = 0 ∨ r = 2 := by rcases u with _ | _ | u <;> simp at hr <;> omega
        have e' : r' = 0 ∨ r' = 2 := by rcases u' with _ | _ | u' <;> simp at hr' <;> omega
        have := inj (by unfold lead; omega) (by unfold lead; omega) hb
        obtain rfl : r = r' := by unfold lead at this; omega
        exact one (by decide) hr hr'
      · rcases u with _ | u <;> rcases u' with _ | u' <;> simp at hr hr' ⊢
  | @commit ds u r o v hr =>
    cases h' with
    | @commit _ _ r' _ _ hr' =>
      refine ⟨?_, rfl⟩
      obtain ⟨-, h2, -, ⟨-, -, -, h⟩ | ⟨-, -, -, -, h⟩⟩ := hx
      · subst h
        have e : (∀ r ∈ fillers (rk k c), r < 4) ∧ (fillers (rk k c)).Nodup := by unfold fillers; split <;> decide
        obtain rfl := inj (lt e.1 hr) (lt e.1 hr') hb
        exact one e.2 hr hr'
      · subst h
        have e : ∀ r ∈ [rk k c, rk k c + 1], r < 4 := by simp; omega
        obtain rfl := inj (lt e hr) (lt e hr') hb
        exact one (by simp) hr hr'

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {x : Entry} {e i0 : E} {fp : Fp} {up : Upd} {l : Loc}

/-- What stands on a thread's list stands in its place. -/
theorem Right.stand (R : W.Right) {y : Ev Loc} (D : W.Do t i x j y e) : Stand k t.1 (wp t) (ln t) (el t) (W.sq (clu t)) x := Gemm.stand x (R.mem D).1

/-- A thread's event at a barrier. -/
theorem Right.own_at (R : W.Right) {r : Thread k × Nat} {b : Access Loc Empty .thread} (hev : W.H.ev e = .own t r j (.acc b)) (hl : l ∈ b.fp) (hw : InWord l) :
    ∃ (i : Nat) (x : Entry), r = (t, i) ∧ W.Do t i x j (.acc b) e ∧ Own k t.1 x.act j b ∧ ∃ rc, W.Rcd t i x rc ∧ ∀ n, (rc.own[j]?).bind (·[n]?) = some (.acc b) → n = 0 := by
  obtain ⟨i, rc, n, rfl, h1, h2, ⟨-, h⟩ | ⟨x, h⟩ | ⟨x, h3, -, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩⟩ := R.own hev
  · exfalso
    obtain ⟨-, h | ⟨st, h, hq⟩⟩ := h
    · simp [h] at h2
    · obtain ⟨st', h4, h5⟩ := bind_mem h2
      rw [h] at h4; obtain rfl := List.mem_singleton.1 h4
      have := hq _ h5
      unfold QuietEv at this
      split at this
      · rename_i h; cases h
        rcases this.2 with h | h
        · obtain ⟨_, rfl⟩ := h _ hl
          exact byte_word hw
        · exact given_word (h _ hl) hw
      · rename_i h; cases h
      · exact this
  · have D : W.Do t i x j (.acc b) e := ⟨h.tag, hev⟩
    obtain ⟨m, hd⟩ := h.did
    exact ⟨i, x, rfl, D, (hd.own_word (R.stand D).far h.ptr h2 hl hw).2, rc, h, fun n hn => (hd.own_word (R.stand D).far h.ptr hn hl hw).1⟩
  · cases h
  · cases h
    obtain rfl := List.mem_singleton.1 hl
    exact (meet_word hw).elim

/-- A unit's event at a barrier, and its place in the record. -/
theorem Right.unit_at (R : W.Right) {b : Access Loc E .unit} (hev : W.H.ev e = .unit i0 b) (hl : l ∈ b.fp) (hw : InWord l) {name : E → Name (Thread k) Loc} (hn : ∀ e, (k.prog d).evAt W.runs (name e) = some ((W.H.ev e).mapE name)) :
    ∃ (t : Thread k) (i : Nat) (x : Entry) (a : AsyncOp) (u n : Nat) (b0 : Access Loc Nat .unit), W.Do t i x 0 (.issue a) i0 ∧ name e = .unit t i u n ∧ Sig k t.1 x.act u n b0 ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i u)⟩ := by
  obtain ⟨t, i, a, hi⟩ := R.issue hev
  obtain ⟨t', i', u, n, rc, b0, h1, h2, h3, h4, h5⟩ := Prog.unit_name hn hev
  obtain ⟨_, _, h6, h7, -⟩ := Prog.own_name hn hi
  cases h6
  rw [h4] at h7; cases h7
  have hl' : l ∈ b0.fp := by rw [← congrArg Access.fp h5]; exact hl
  obtain ⟨i', rc', n', h, h8, h9, h10⟩ := R.own hi
  obtain rfl : i = i' := congrArg Prod.snd h
  obtain rfl := Option.some.inj (h2.symm.trans h8)
  rcases h10 with ⟨-, h⟩ | ⟨x, h⟩ | ⟨x, -, -, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · rw [h.1] at h3; cases h3
  · have D : W.Do t i x 0 (.issue a) i0 := ⟨h.tag, hi⟩
    obtain ⟨m, hd⟩ := h.did
    exact ⟨t, i, x, a, u, n, b0, D, h1, hd.unit_word (R.stand D).far h.ptr h3 hl' hw, h5⟩
  · cases h
  · cases h

/-- Which updates an action does to which barriers. -/
inductive _root_.Lachesis.Gemm.Reaches (k : KLaunch) (c : Nat) : Act → Fp → Upd → Prop
  | arrive : Reaches k c (.arrive r o tx wr s) (mb (bl k c r) o) (.mb 1 (tx : Nat))
  | barArr : Reaches k c (.barArr b n) [.bar c b] (.bar (n, none) 0 n 1)
  | barSync : Reaches k c (.barSync b n) [.bar c b] (.bar (n, none) 0 n 1)
  | ask (hr : r < 4) : Reaches k c (.ask s) (mb (bl k c r) (ansAt s)) (.mb 0 (-(16 : Nat)))
  | load (hr : r ∈ ds) : Reaches k c (.load ds o o' a X Y Z) (mb (bl k c (lead r)) o') (.mb 0 (-(8192 : Nat)))
  | commit (hr : r ∈ ds) : Reaches k c (.commit o ds) (mb (bl k c r) o) (.mb 1 0)

theorem _root_.Lachesis.Gemm.Own.reach {c : Nat} {a : Act} {s b v} (h : Own k c a j ⟨fp, .rmw s up b v⟩) : Reaches k c a fp up ∧ (∃ wr sc, s = .strong (.relaxed, wr) sc) ∧ (match b with | some (.wait _) => False | _ => True) := by
  cases h <;> exact ⟨by constructor, ⟨_, _, rfl⟩, trivial⟩
theorem _root_.Lachesis.Gemm.Own.stage {c j' : Nat} {a : Act} {s b v s' b' v'} {fp' : Fp} {up' : Upd} (h : Own k c a j ⟨fp, .rmw s up b v⟩) (h' : Own k c a j' ⟨fp', .rmw s' up' b' v'⟩) : j = j' := by
  cases h <;> cases h' <;> rfl
theorem do_eq {y y' : Ev Loc} {i' j' : Nat} {x' : Entry} {e' : E} (D : W.Do t i x j y e) (D' : W.Do t i' x' j' y' e') (h : i = i') : x = x' := by
  subst h; exact Option.some.inj (D.tag.symm.trans D'.tag)

theorem Right.hit (R : W.Right) (h : W.Hit t i x fp up e i0) (hl : l ∈ fp) (hw : InWord l) :
    Reaches k t.1 x.act fp up ∧ Ring.Update W.H e up ∧ W.H.fp e = fp ∧ (∃ j y, W.Do t i x j y i0) ∧ (e = i0 ∨ W.H.issueOf e = some i0) ∧ W.H.Effect i0 ∧ ¬W.H.WriteOnly i0 := by
  cases h with
  | @own j s b v e D =>
    obtain ⟨i', x', h, D', ho, -⟩ := R.own_at D.ev hl hw
    obtain rfl : i = i' := congrArg Prod.snd h
    obtain rfl := do_eq D D' rfl
    obtain ⟨h1, ⟨wr, sc, rfl⟩, h3⟩ := ho.reach
    have ha : W.H.acc? e = some ⟨.thread, .rmw (.strong (.relaxed, wr) sc) up b v⟩ := by simp [Exec.acc?, D.ev, Op.mapR]
    refine ⟨h1, ⟨_, _, _, _, _, ha, by cases b with | none => trivial | some u => cases u <;> first | trivial | exact h3⟩, by simp [Exec.fp, D.ev, Ev.fp], ⟨_, _, D⟩, .inl rfl, .inl ?_, ?_⟩
    · simp [Exec.Writes, D.ev, ha, Op.writes]
    · simp [Exec.WriteOnly, Exec.Reads, ha, Op.reads]
  | @unit a v e i0 D he =>
    obtain ⟨name, -, -, hn, -⟩ := id W.he
    obtain ⟨t', i', x', a', u, n, b0, D', -, hs, hb⟩ := R.unit_at he hl hw hn
    obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
    obtain rfl : i = i' := congrArg Prod.snd h
    obtain rfl := do_eq D D' rfl
    have ha : W.H.acc? e = some ⟨.unit, .rmw (.strong (.relaxed, .release) .cluster) up none v⟩ := by simp [Exec.acc?, he, Access.signal]
    refine ⟨?_, ⟨_, _, _, _, _, ha, trivial⟩, by simp [Exec.fp, he, Access.signal], ⟨_, _, D⟩, .inr (by simp [Exec.issueOf, he]), .inr (.inr (.inl ⟨e, by simp [Exec.issueOf, he]⟩)), ?_⟩
    · clear D D'
      generalize x.act = a at *
      cases hs with
      | ask hr => cases hb; exact .ask hr
      | load hr => cases hb; exact .load (List.mem_of_getElem? hr)
      | commit hr => cases hb; exact .commit (List.mem_of_getElem? hr)
    · simp [Exec.WriteOnly, Exec.Writes, Exec.acc?, D.ev]

/-- A stage has one access of a barrier. -/
theorem Right.only (R : W.Right) {b b' : Access Loc Empty .thread} {e' : E} {l' : Loc} (D : W.Do t i x j (.acc b) e) (D' : W.Do t i x j (.acc b') e') (hl : l ∈ b.fp) (hw : InWord l) (hl' : l' ∈ b'.fp) (hw' : InWord l') : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  obtain ⟨i2, x2, h, -, -, rc, hr, hz⟩ := R.own_at D.ev hl hw
  obtain rfl : i = i2 := congrArg Prod.snd h
  obtain ⟨i3, x3, h, -, -, rc', hr', hz'⟩ := R.own_at D'.ev hl' hw'
  obtain rfl : i = i3 := congrArg Prod.snd h
  obtain rfl := Option.some.inj (hr.rec_.symm.trans hr'.rec_)
  obtain ⟨n, m, h1, h2, h3⟩ := Prog.own_name hn D.ev
  obtain ⟨n', m', h1', h2', h3'⟩ := Prog.own_name hn D'.ev
  cases h1; cases h1'
  simp only [ownAt, hr.rec_, Option.bind_some] at h3 h3'
  obtain rfl := hz _ h3; obtain rfl := hz' _ h3'
  exact inj (h2.trans h2'.symm)

/-- An entry reaches a barrier once. -/
theorem Right.hit_unique (R : W.Right) {e' i1 : E} {up' : Upd} (h : W.Hit t i x fp up e i0) (h' : W.Hit t i x fp up' e' i1) (hl : l ∈ fp) (hw : InWord l) : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := id W.he
  cases h with
  | own D =>
    obtain ⟨i2, x2, h, D2, ho, -⟩ := R.own_at D.ev hl hw
    obtain rfl : i = i2 := congrArg Prod.snd h
    obtain rfl := do_eq D D2 rfl
    cases h' with
    | own D' =>
      obtain ⟨i3, x3, h, D3, ho', -⟩ := R.own_at D'.ev hl hw
      obtain rfl : i = i3 := congrArg Prod.snd h
      obtain rfl := do_eq D D3 rfl
      obtain rfl := ho.stage ho'
      exact R.only D D' hl hw hl hw
    | unit D' he' =>
      obtain ⟨t', i', x', a', u, n, b0, D3, -, hs, hb⟩ := R.unit_at he' hl hw hn
      obtain ⟨rfl, h, -⟩ := Event.own.inj (D'.ev.symm.trans D3.ev)
      obtain rfl : i = i' := congrArg Prod.snd h
      obtain rfl := do_eq D D3 rfl
      generalize x.act = a at *
      cases ho <;> cases hs
  | unit D he =>
    obtain ⟨t', i', x', a', u, n, b0, D2, h1, hs, hb⟩ := R.unit_at he hl hw hn
    obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D2.ev)
    obtain rfl : i = i' := congrArg Prod.snd h
    obtain rfl := do_eq D D2 rfl
    cases h' with
    | own D' =>
      obtain ⟨i3, x3, h, D3, ho', -⟩ := R.own_at D'.ev hl hw
      obtain rfl : i = i3 := congrArg Prod.snd h
      obtain rfl := do_eq D D3 rfl
      generalize x.act = a at *
      cases ho' <;> cases hs
    | unit D' he' =>
      obtain ⟨t', i', x', a', u', n', b0', D3, h1', hs', hb'⟩ := R.unit_at he' hl hw hn
      obtain ⟨rfl, h, -⟩ := Event.own.inj (D'.ev.symm.trans D3.ev)
      obtain rfl : i = i' := congrArg Prod.snd h
      obtain rfl := do_eq D D3 rfl
      obtain ⟨rfl, rfl⟩ := hs.inj W.set t.1.isLt (R.stand D) hs' ((congrArg Access.fp hb).symm.trans (congrArg Access.fp hb'))
      exact inj (h1.trans h1'.symm)

/-- An event reaches a barrier for one entry. -/
theorem Hit.one {u : Thread k} {i' : Nat} {x' : Entry} {fp' : Fp} {up' : Upd} {i1 : E} (h : W.Hit t i x fp up e i0) (h' : W.Hit u i' x' fp' up' e i1) : t = u ∧ i = i' ∧ x = x' := by
  have key {t u : Thread k} {i i' : Nat} {x x' : Entry} {j j' : Nat} {y y' : Ev Loc} {e : E} (D : W.Do t i x j y e) (D' : W.Do u i' x' j' y' e) : t = u ∧ i = i' ∧ x = x' := by
    obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
    obtain rfl : i = i' := congrArg Prod.snd h
    exact ⟨rfl, rfl, do_eq D D' rfl⟩
  cases h with
  | own D =>
    cases h' with
    | own D' => exact key D D'
    | unit D' he' => exact nomatch D.ev.symm.trans he'
  | unit D he =>
    cases h' with
    | own D' => exact nomatch D'.ev.symm.trans he
    | unit D' he' =>
      obtain rfl := (Event.unit.inj (he.symm.trans he')).1
      exact key D D'

end World
end Lachesis.Gemm
