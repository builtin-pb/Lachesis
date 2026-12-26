import Proofs.Kit.Facts

/-!
# Orders that cross launches, addresses and proxies

How an access of one launch comes before an access of another in causality order, on any host: through the start of a launch after its prerequisites, and through a word that carries a release to an acquiring wait at another address. A step or path is every operation's (`BaseEdge`, `BasePath`), as no restricted fence and no `tcgen05` instruction is on it. -/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {a b c f i r s u w x y z : E}

/-- A place on a path where two addresses of one memory count as one: a `fence.proxy.alias`, or a launch's start. -/
def Aliases (G : Exec I E) (c : E) : Prop := (∃ t r k, G.ev c = .own t r k (.fence .aliased)) ∨ G.IsStart c

/-- `x`'s way to `y` needs no crossing of addresses or has one: `y` names the memory as `x` does, or some place on it crosses. -/
def Reaches (G : Exec I E) (x y : E) : Prop :=
  G.BasePath x y ∧ (G.address x = G.address y ∨ ∃ c, G.Aliases c ∧ (x = c ∨ G.BasePath x c) ∧ (c = y ∨ G.BasePath c y))

theorem along (h : x = y ∨ G.BasePath x y) (o : E) : G.Along o x y := by
  rcases h with rfl | h
  exacts [.refl, h.along o]

theorem Reaches.preserved (h : G.Admitted) (hr : G.Reaches x y) (px : G.proxy x = .generic) (py : G.proxy y = .generic) :
    G.ProxyPreserved x y :=
  ⟨h.base_ne hr.1, .inr ⟨x, ⟨x, .refl, .refl⟩, .inl px, .inl ⟨py, hr.2.imp (⟨·, hr.1.along x⟩)
    fun ⟨c, hc, h1, h2⟩ => ⟨c, hc, along h1 x, along h2 x⟩⟩⟩⟩

/-- A generic access that reaches another precedes it in causality order. -/
theorem Reaches.cause (h : G.Admitted) (hr : G.Reaches x y) (px : G.proxy x = .generic) (py : G.proxy y = .generic) :
    G.Cause x y := .inl (hr.preserved h px py)

/-- What a wait has seen comes before whatever the wait reaches at its own address, or past a crossing. -/
theorem Obs.cause (h : G.Admitted) (ho : G.Obs a r) (hr : G.Reaches r y) (pr : G.proxy r = .generic)
    (py : G.proxy y = .generic) : G.Cause a y := .inr (.inl ⟨r, ho, hr.preserved h pr py⟩)

/-- A releasing access that a wait has seen synchronizes with it. -/
theorem told_edge (ho : G.Obs a r) (ha : G.rel a) (hr : G.HeadsAcquire r) (hq : G.acq r) (hm : G.MorallyStrong a r)
    (hne : a ≠ r) (fa : ¬G.IsRestrictedFence a) (fr : ¬G.IsRestrictedFence r) : G.BaseEdge a r :=
  (Sync.of_obs ho ha hr hq hm hne).edge fa fr

variable {I : Ids} {E : Type} {G : Exec I E} {a b c s x y : E}

/-! ## An order in time that starts too

Execution precedence (`Exec.Before`) lets a thread's plain load, or its wait's, stand unordered with the start of its own launch, since a start's wait does not acquire. `InTime` puts the start before all of its thread and is still an order in which nothing precedes itself. -/

/-- `s` has started a launch after another. -/
def Began (G : Exec I E) (s : E) : Prop := G.IsStart s ∧ ∃ x, G.AfterGrid x s

/-- One step in time: what waits for what, what a value depends on, and a launch's start before its thread's other events. -/
def Step (G : Exec I E) (a b : E) : Prop := G.Enables a b ∨ G.Dep a b ∨ G.Began a ∧ G.po a b

def InTime (G : Exec I E) : E → E → Prop := Relation.TransGen G.Step

/-- What an event has waited for: a step in time leads to it that is more than the value it reads. -/
def Prior (G : Exec I E) (x y : E) : Prop := ∃ v, (x = v ∨ G.InTime x v) ∧ (G.Enables v y ∨ G.Began v ∧ G.po v y)

theorem Prior.later (h : G.Prior x y) : G.InTime x y := by
  obtain ⟨v, h, h'⟩ := h
  have : G.InTime v y := .single (h'.imp_right .inr)
  exact h.elim (· ▸ this) (·.trans this)

theorem InTime.prior (h : G.InTime x y) (h' : G.Prior y a) : G.Prior x a := by
  obtain ⟨v, h1, h2⟩ := h'
  exact ⟨v, .inr (h1.elim (· ▸ h) (h.trans ·)), h2⟩

theorem po_own (h : G.po a b) : (∃ t r k x, G.ev a = .own t r k x) ∧ ∃ t r k x, G.ev b = .own t r k x := by
  obtain ⟨_, _, _, _, _, _, _, ha, hb, -⟩ := h
  exact ⟨⟨_, _, _, _, ha⟩, _, _, _, _, hb⟩

/-- An effect of a thread is held by its launch's start. -/
theorem start_holds (hs : G.Began s) (hp : G.po s b) (hb : G.Effect b) : G.Before s b := by
  obtain ⟨⟨t, r, k, he⟩, prior⟩ := hs
  exact .single (.inl (.inl ⟨.inr (prior.imp fun _ h => .inr h), hp, .inr ⟨hb, .inl (by simp [Reads, acc?, he])⟩⟩))

/-- A way in time is one of execution precedence, but for a last stretch from a start along its thread. -/
theorem InTime.before (h' : G.Admitted) (trans : ∀ {a b c}, G.po a b → G.po b c → G.po a c)
    (h : G.InTime a b) : G.Before a b ∨ ∃ s, G.Began s ∧ G.po s b ∧ (a = s ∨ G.Before a s) := by
  have ext {s c} (q : a = s ∨ G.Before a s) (h : G.Before s c) : G.Before a c := q.elim (· ▸ h) (·.trans h)
  induction h with
  | single h =>
    rcases h with h | h | ⟨hs, h⟩
    exacts [.inl (.single (.inl h)), .inl (.single (.inr h)), .inr ⟨_, hs, h, .inl rfl⟩]
  | @tail b c _ h ih =>
    rcases ih with ih | ⟨s, hs, hsb, hq⟩
    · rcases h with h | h | ⟨hs, h⟩
      exacts [.inl (ih.tail (.inl h)), .inl (ih.tail (.inr h)), .inr ⟨_, hs, h, .inr ih⟩]
    · obtain ⟨⟨t, r, k, hse⟩, -⟩ := id hs
      obtain ⟨-, t', r', k', y, hbe⟩ := po_own hsb
      have hold (hb : G.Effect b) : G.Before s b := start_holds hs hsb hb
      rcases h with h | h | ⟨-, h⟩
      · rcases h with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨t1, h2, h3⟩
        · exact .inr ⟨s, hs, trans hsb h, hq⟩
        · exact .inl (ext hq ((hold (.inr (.inr (.inl ⟨c, h⟩)))).tail (.inl (.inr (.inl h)))))
        · rcases h.2 with ⟨⟨i, hi, -⟩, -⟩ | ⟨i, _, ⟨hi, -⟩, -⟩ <;> simp [issueOf, hbe] at hi
        · refine .inl (ext hq (.single (.inl (.inr (.inr (.inr ⟨t1, ?_, h3⟩))))))
          obtain ⟨_, _, _, _, _, _, _, ha, hb, -⟩ := hsb
          rw [hbe] at hb; obtain ⟨rfl, -⟩ := Event.own.inj hb
          simpa [thOf, ha, hbe] using h2
      · rcases h with ⟨⟨i, hi, -⟩, -⟩ | ⟨l, h⟩
        · simp [issueOf, hbe] at hi
        · exact .inl (ext hq ((hold (.inl (h'.wf.rf_wf _ _ _ h).1)).tail (.inr (.inr ⟨l, h⟩))))
      · exact .inr ⟨s, hs, trans hsb h, hq⟩

/-- Nothing precedes itself. -/
theorem InTime.irrefl (h' : G.Admitted) (trans : ∀ {a b c}, G.po a b → G.po b c → G.po a c) (wf : WellFounded G.po) (x : E) : ¬G.InTime x x := by
  have start : ∀ s, G.Began s → ¬G.InTime s s := fun s => wf.induction (C := fun s => G.Began s → ¬G.InTime s s) s fun s ih hs h => by
    rcases h.before h' trans with h | ⟨s', hs', hp, rfl | h⟩
    · exact h'.noThinAir s h
    · exact wf.irrefl.irrefl _ hp
    · exact ih s' hp hs' (.head (.inr (.inr ⟨hs', hp⟩)) (Relation.TransGen.mono (fun _ _ h => h.imp_right .inl) _ _ h))
  intro h
  rcases h.before h' trans with h | ⟨s, hs, hp, rfl | h⟩
  · exact h'.noThinAir x h
  · exact wf.irrefl.irrefl _ hp
  · exact start s hs (.head (.inr (.inr ⟨hs, hp⟩)) (Relation.TransGen.mono (fun _ _ h => h.imp_right .inl) _ _ h))

/-! ## How one event comes before another

In causality order and in time at once, more or less strongly: `HeldBy`, `y` has waited for `x`; `Ahead`, `y` has waited for what `x` had waited for; `ComesTo`, that at one address, or with a crossing of addresses on the way; `Crosses`, held with a crossing. An event that reads a word is not held back by what it reads from another thread, so time is counted by what each has waited for (`Prior`). -/

/-- `x` comes before `y`, whatever addresses they go by, and `y` has waited for what `x` had waited for. -/
def Ahead (G : Exec I E) (x y : E) : Prop := G.BasePath x y ∧ ∀ u, G.Prior u x → G.Prior u y

/-- `x` comes before `y` for whoever goes by its address, and `y` has waited for what `x` had waited for. -/
def ComesTo (G : Exec I E) (x y : E) : Prop := G.Reaches x y ∧ ∀ u, G.Prior u x → G.Prior u y

/-- `x` comes before `y`, which has waited for it, and addresses are crossed on the way. -/
def Crosses (G : Exec I E) (x y : E) : Prop :=
  G.BasePath x y ∧ G.Prior x y ∧ ∃ c, G.Aliases c ∧ (x = c ∨ G.BasePath x c) ∧ (c = y ∨ G.BasePath c y)

section
variable {x y z : E}

theorem Crosses.comes (h : G.Crosses x y) : G.ComesTo x y := ⟨⟨h.1, .inr h.2.2⟩, fun _ hu => hu.later.prior h.2.1⟩

/-- A crossing anywhere on a way is one on the whole. -/
theorem Crosses.on (h : G.Crosses x y) (h' : G.BasePath y z) (l : G.Prior y z) : G.Crosses x z := by
  obtain ⟨h1, h2, c, hc, h3, h4⟩ := h
  exact ⟨h1.trans h', h2.later.prior l, c, hc, h3, .inr (h4.elim (· ▸ h') (·.trans h'))⟩

theorem Crosses.from_ (h : G.Crosses y z) (h' : G.BasePath x y) (l : G.InTime x y) : G.Crosses x z := by
  obtain ⟨h1, h2, c, hc, h3, h4⟩ := h
  exact ⟨h'.trans h1, l.prior h2, c, hc, .inr (h3.elim (· ▸ h') (h'.trans ·)), h4⟩

theorem Crosses.trans (h : G.Crosses x y) (h' : G.Crosses y z) : G.Crosses x z := h.on h'.1 h'.2.1

theorem ComesTo.trans (h : G.ComesTo x y) (h' : G.ComesTo y z) : G.ComesTo x z := by
  refine ⟨⟨h.1.1.trans h'.1.1, ?_⟩, fun u hl => h'.2 u (h.2 u hl)⟩
  rcases h.1.2 with h1 | ⟨c, hc, h1, h2⟩
  · rcases h'.1.2 with h2 | ⟨c, hc, h2, h3⟩
    · exact .inl (h1.trans h2)
    · exact .inr ⟨c, hc, .inr (h2.elim (· ▸ h.1.1) (h.1.1.trans ·)), h3⟩
  · exact .inr ⟨c, hc, h1, .inr (h2.elim (· ▸ h'.1.1) (·.trans h'.1.1))⟩

/-- What comes before `x` comes before whatever `x` reaches with a crossing, by its address. -/
theorem Ahead.crosses (h : G.Ahead x y) (h' : G.Crosses y z) : G.ComesTo x z := by
  obtain ⟨h1, h2, c, hc, h3, h4⟩ := h'
  exact ⟨⟨h.1.trans h1, .inr ⟨c, hc, .inr (h3.elim (· ▸ h.1) (h.1.trans ·)), h4⟩⟩, fun u hl => (h.2 u hl).later.prior h2⟩

end

variable {x y z : E}

/-- `x` comes before `y`, which has waited for it. -/
def HeldBy (G : Exec I E) (x y : E) : Prop := G.BasePath x y ∧ G.Prior x y

theorem HeldBy.ahead {x y : E} (h : G.HeldBy x y) : G.Ahead x y := ⟨h.1, fun _ hu => hu.later.prior h.2⟩
theorem HeldBy.trans {x y z : E} (h : G.HeldBy x y) (h' : G.HeldBy y z) : G.HeldBy x z := ⟨h.1.trans h'.1, h.2.later.prior h'.2⟩
theorem Ahead.trans {x y z : E} (h : G.Ahead x y) (h' : G.Ahead y z) : G.Ahead x z := ⟨h.1.trans h'.1, fun u hu => h'.2 u (h.2 u hu)⟩
theorem Ahead.comes {x y : E} (h : G.Ahead x y) (ha : G.address x = G.address y) : G.ComesTo x y := ⟨⟨h.1, .inl ha⟩, h.2⟩

/-- **What a thread has waited for by an event, it has waited for by a later read-modify-write.** -/
theorem Prior.po {u x b : E} (trans : ∀ {a b c}, G.po a b → G.po b c → G.po a c) (h : G.Prior u x) (hp : G.po x b)
    (hb : G.Writes b ∧ G.Reads b) : G.Prior u b := by
  have eff : G.Effect b := .inl hb.1
  have late : ¬G.WriteOnly b := fun q => q.2 hb.2
  obtain ⟨v, hu, hv⟩ := h
  obtain ⟨-, t, r, k, y, hx⟩ : _ ∧ ∃ t r k y, G.ev x = .own t r k y := by
    obtain ⟨h1, -⟩ := po_own hp; exact ⟨trivial, h1⟩
  have through (hw : G.IsWait x) (hvx : G.InTime v x) : G.Prior u b :=
    ⟨x, .inr (hu.elim (· ▸ hvx) (·.trans hvx)), .inl (.inl ⟨hw, hp, .inr ⟨eff, .inr (.inl late)⟩⟩)⟩
  rcases hv with hv | ⟨hs, hv⟩
  · have later : G.InTime v x := .single (.inl hv)
    rcases hv with ⟨hw, hv, h⟩ | h | ⟨h, -⟩ | h
    · exact ⟨v, hu, .inl (.inl ⟨hw, trans hv hp, .inr ⟨eff, .inr (.inl late)⟩⟩)⟩
    · simp [issueOf, hx] at h
    · exact through (.inr ⟨v, .inl h⟩) later
    · exact through (.inr ⟨v, .inr h⟩) later
  · exact ⟨v, hu, .inr ⟨hs, trans hv hp⟩⟩

end Lachesis.Exec
