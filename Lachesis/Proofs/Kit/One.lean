import Model.Prog

/-!
# One launch

Most of the library is about one launch, whose program and execution are so by type: `Prog Th Cta Clu L R` and `ids Th
Cta Clu L` leave `HostProgram` at its default. `Ids.One` says it of identities `I`, found by instance, and what the
model asks of launches together then holds or falls away: each byte has one address, one device holds every event, and
nothing waits for another launch. -/

namespace Lachesis

/-- The identities of one launch, each byte at one address. -/
class Ids.One (I : Ids) : Prop where
  host : I.host = {}

instance {Th Cta Clu L : Type} [Inhabited Cta] : (ids Th Cta Clu L).One := ⟨rfl⟩

@[simp] theorem HostProgram.address_none {Clu L : Type} {l d p} (fp : List L) :
    HostProgram.address (Clu := Clu) { launch := l, device := d, prereqs := p } fp = none := rfl

variable {I : Ids} [I.One]

@[simp] theorem Ids.mapped_one : I.host.mapped = none := by rw [Ids.One.host]

@[simp] theorem Ids.address_one (fp : List I.Loc) : I.host.address fp = none := by rw [Ids.One.host]; rfl

namespace Exec

variable {E : Type} {G : Exec I E}

@[simp] theorem address_one (e : E) : G.address e = none := by unfold address; split <;> simp

@[simp] theorem deviceOf_one (e : E) : G.deviceOf e = 0 := by simp [deviceOf, launchAt, Ids.One.host]

theorem no_prereq (t t' : I.Th) : ¬G.Prereq t t' := by simp [Prereq, Ids.One.host]

@[simp] theorem no_grid (u w : E) : ¬G.AfterGrid u w := fun ⟨_, _, _, _, _, h⟩ => no_prereq _ _ h

theorem gridsEnded_one : G.GridsEnded := fun _ _ _ _ _ h => (no_prereq _ _ h).elim

/-- One launch holds every cluster that has a thread left: no launch is waited for, and none other keeps one out. -/
theorem KeptBack.none {D : E → Prop} {R : I.Clu → Prop} (e : E) : ¬G.KeptBack D R e := by
  rintro ⟨_, -, -, ⟨_, h, -⟩ | ⟨_, -, -, h, -⟩⟩
  · exact no_prereq _ _ h
  · exact h (by simp [launchOf, Ids.One.host])

/-- What holds back a thread of one launch is a wait of its own. -/
theorem HangAt.held {D : E → Prop} {R : I.Clu → Prop} (h : G.HangAt D R) :
    ∀ e, G.IsThread e → ¬D e → ∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e) := fun e he hn =>
  (((h.2.1.2 e he).1 hn).resolve_right (KeptBack.none e)).2

/-- `HangAt`'s second condition in one launch, every cluster held: what precedes a done event of its thread is done, and
every thread event not done is a wait or after it. -/
theorem all_held {D : E → Prop} (before : ∀ a e, D e → G.po a e → D a)
    (h : ∀ e, G.IsThread e → ¬D e → ∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e)) :
    G.Holds D (fun _ => True) ∧ ∀ e, G.IsThread e → (¬D e ↔
      True ∧ (∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e)) ∨ G.KeptBack D (fun _ => True) e) :=
  ⟨⟨fun _ _ _ => trivial, fun _ _ hp => (no_prereq _ _ hp).elim⟩, fun e he => ⟨fun hn => .inl ⟨trivial, h e he hn⟩,
    fun hw hd => (hw.resolve_right (KeptBack.none e)).2.elim fun b ⟨hb, hbe⟩ => hb.1 (hbe.elim (· ▸ hd) (before b e hd))⟩⟩

/-- Only a thread's own event blocks. -/
theorem blocks_thread {b : E} (h : G.blocks b) : G.IsThread b := by
  unfold blocks acc? at h
  cases he : G.ev b with
  | own t r k x => exact ⟨t, r, k, x, he⟩
  | init => simp [he] at h
  | unit i a => obtain ⟨_, op⟩ := a; cases op <;> simp [he, Op.blocks] at h

/-- A stall of one launch is one with every cluster held. -/
theorem HangAt.whole {D : E → Prop} {R : I.Clu → Prop} (h : G.HangAt D R) : G.HangAt D := by
  have R' (e) (he : G.IsThread e) (hn : ¬D e) := (((h.2.1.2 e he).1 hn).resolve_right (KeptBack.none e)).1
  obtain ⟨h1, h2, h3, h5, h6, H, hr, ha, hw⟩ := id h
  refine ⟨h1, ⟨⟨fun _ _ _ => trivial, fun _ _ hp => (no_prereq _ _ hp).elim⟩, fun e he => ?_⟩, h3, h5, h6, H, hr, ha,
    fun b hb _ => hw b hb (R' b (blocks_thread hb.2.1) hb.1)⟩
  refine ⟨fun hn => .inl ⟨trivial, h.held e he hn⟩, fun hw hd => ?_⟩
  exact (h2.2 e he).2 (.inl ⟨h2.1.1 e he hd, (hw.resolve_right (KeptBack.none e)).2⟩) hd

end Exec
end Lachesis
