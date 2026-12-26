import Model.Prog

/-!
# The bytes a launch names, and one launch

The host may map a byte at several addresses (`HostProgram.mapped`), so the locations an access names (`Ev.fp`) are the
bytes it touches (`Exec.fp`) through `Ids.byte`. A location that is the one name of itself (`Ids.Lone`), as every place
is that is not in memory the host maps, is touched where it is named.

Much of the library is about one launch, whose program and execution are so by type: `Prog Th Cta Clu L R` and `ids Th
Cta Clu L` leave `HostProgram` at its default. `Ids.One` says it of identities `I`, found by instance, and what the
model asks of launches together then holds or falls away: each byte has one address, one device holds every event, and
nothing waits for another launch. -/

namespace Lachesis

/-- The byte that a location a thread names is (`HostProgram.mapped`). -/
def Ids.byte (I : Ids) (l : I.Loc) : I.Loc := match I.host.mapped with | none => l | some f => (f l).1

theorem Ids.map_byte (I : Ids) (fp : List I.Loc) :
    fp.map I.byte = match I.host.mapped with | none => fp | some f => fp.map (f · |>.1) := by
  unfold Ids.byte
  cases I.host.mapped <;> simp

/-- **Byte `l` has one name, itself**: the host maps it at no other address. -/
class Ids.Lone (I : Ids) (l : I.Loc) : Prop where
  name : ∀ l', I.byte l' = l ↔ l' = l

theorem Ids.Lone.byte {I : Ids} {l : I.Loc} (h : I.Lone l) : I.byte l = l := (h.name l).2 rfl

theorem Ids.Lone.mem {I : Ids} {l : I.Loc} (h : I.Lone l) {fp : List I.Loc} : l ∈ fp.map I.byte ↔ l ∈ fp := by
  simp only [List.mem_map, h.name, exists_eq_right]

/-- Names of lone bytes are the bytes. -/
theorem Ids.Lone.map {I : Ids} {fp : List I.Loc} (h : ∀ l ∈ fp.map I.byte, I.Lone l) : fp.map I.byte = fp :=
  (List.map_congr_left fun l hl => ((h _ (List.mem_map_of_mem hl)).name l).1 rfl |>.symm).trans (List.map_id' _)

namespace Exec

variable {I : Ids} {E : Type} {G : Exec I E} {e a b : E}

/-- The bytes a thread's event touches are those it names. -/
theorem fp_own {t r k x} (h : G.ev e = .own t r k x) : G.fp e = x.fp.map I.byte := by
  simp only [fp, h, Ids.map_byte]; cases I.host.mapped <;> rfl

/-- The bytes a unit's access touches are those it names. -/
theorem fp_unit {i a} (h : G.ev e = .unit i a) : G.fp e = a.fp.map I.byte := by
  simp only [fp, h, Ids.map_byte]; cases I.host.mapped <;> rfl

theorem address_own {t r k x} (h : G.ev e = .own t r k x) : G.address e = I.host.address x.fp := by simp [address, h]

theorem address_unit {i a} (h : G.ev e = .unit i a) : G.address e = I.host.address a.fp := by simp [address, h]

/-- An event that is no initial value touches the bytes it names, at its first one's address. -/
theorem fp_raw (h : ¬G.IsInit e) : ∃ fp, G.fp e = fp.map I.byte ∧ G.address e = I.host.address fp := by
  cases he : G.ev e with
  | init l v => exact (h ⟨l, v, he⟩).elim
  | own t r k x => exact ⟨_, fp_own he, address_own he⟩
  | unit i a => exact ⟨_, fp_unit he, address_unit he⟩

/-- **Two events of one byte that has one name name it at one address.** -/
theorem address_word {l : I.Loc} [hl : I.Lone l] (hone : ∀ e l', G.In e l → G.In e l' → l' = l) (ia : ¬G.IsInit a)
    (ib : ¬G.IsInit b) (ha : G.In a l) (hb : G.In b l) : G.address a = G.address b := by
  have key : ∀ {e}, ¬G.IsInit e → G.In e l → G.address e = I.host.address [l] := fun {e} hi he => by
    obtain ⟨fp, h1, h2⟩ := fp_raw hi
    rw [h2]
    cases fp with
    | nil => simp [In, h1] at he
    | cons x fp =>
      obtain rfl : x = l := (hl.name x).1 (hone e _ he (by simp [In, h1]))
      rfl
  rw [key ia ha, key ib hb]

/-- What keeps a thread's event undone at a stall: a wait of its thread, or another launch. -/
theorem HangAt.held_or {D : E → Prop} {R : I.Clu → Prop} (h : G.HangAt D R) :
    ∀ e, G.IsThread e → ¬D e → (∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e)) ∨ G.KeptBack D R e :=
  fun e he hn => ((h.2.1.2 e he).1 hn).imp_left (·.2)

/-- Only a thread's own event blocks. -/
theorem blocks_thread {b : E} (h : G.blocks b) : G.IsThread b := by
  unfold blocks acc? at h
  cases he : G.ev b with
  | own t r k x => exact ⟨t, r, k, x, he⟩
  | init => simp [he] at h
  | unit i a => obtain ⟨_, op⟩ := a; cases op <;> simp [he, Op.blocks] at h

end Exec

/-- The identities of one launch, each byte at one address. -/
class Ids.One (I : Ids) : Prop where
  host : I.host = {}

instance {Th Cta Clu L : Type} [Inhabited Cta] : (ids Th Cta Clu L).One := ⟨rfl⟩

@[simp] theorem HostProgram.address_none {Clu L : Type} {l d p} (fp : List L) :
    HostProgram.address (Clu := Clu) { launch := l, device := d, prereqs := p } fp = none := rfl

variable {I : Ids} [I.One]

@[simp] theorem Ids.mapped_one : I.host.mapped = none := by rw [Ids.One.host]

@[simp] theorem Ids.address_one (fp : List I.Loc) : I.host.address fp = none := by rw [Ids.One.host]; rfl

@[simp] theorem Ids.byte_one (l : I.Loc) : I.byte l = l := by simp [Ids.byte]

instance Ids.lone_one (l : I.Loc) : I.Lone l := ⟨by simp⟩

namespace Exec

variable {E : Type} {G : Exec I E}

@[simp] theorem address_one (e : E) : G.address e = none := by unfold address; split <;> simp

@[simp] theorem deviceOf_one (e : E) : G.deviceOf e = 0 := by simp [deviceOf, launchAt, Ids.One.host]

theorem no_prereq (t t' : I.Th) : ¬G.Prereq t t' := by simp [Prereq, Ids.One.host]

theorem no_flight (t t' : I.Th) : ¬G.InFlight t t' := by simp [InFlight, Ids.One.host]

theorem no_waitsFor (w : E) (t : I.Th) : ¬G.WaitsFor w t := fun ⟨_, _, h⟩ =>
  h.elim (no_prereq _ _ ·.2) (no_flight _ _ ·.2)

@[simp] theorem no_grid (u w : E) : ¬G.AfterGrid u w := fun ⟨_, _, h⟩ => no_waitsFor _ _ h

theorem gridsEnded_one : G.GridsEnded := ⟨fun _ _ h => (no_waitsFor _ _ h).elim, fun _ _ _ _ _ h => (no_flight _ _ h).elim⟩

@[simp] theorem no_start (u w : E) : ¬G.Starts u w := fun h =>
  h.elim (no_grid u w ·.1) fun ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ => no_flight _ _ h

@[simp] theorem not_visible (x y : E) : ¬G.MadeVisible x y := fun ⟨_, w, h, _⟩ => no_grid x w h

/-- One launch holds every cluster that has a thread left: no launch is waited for, and none other keeps one out. -/
theorem KeptBack.none {D : E → Prop} {R : I.Clu → Prop} (e : E) : ¬G.KeptBack D R e := by
  rintro ⟨_, -, ⟨-, _, _, h, -⟩ | ⟨-, ⟨_, h, -⟩ | ⟨_, -, -, h, -⟩⟩⟩
  · exact no_waitsFor _ _ h
  · exact h.elim (no_prereq _ _) (no_flight _ _)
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
  ⟨⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun hp => (no_prereq _ _ hp).elim, fun hp => (no_flight _ _ hp).elim⟩⟩, fun e he => ⟨fun hn => .inl ⟨trivial, h e he hn⟩,
    fun hw hd => (hw.resolve_right (KeptBack.none e)).2.elim fun b ⟨hb, hbe⟩ => hb.1 (hbe.elim (· ▸ hd) (before b e hd))⟩⟩

/-- A stall of one launch is one with every cluster held. -/
theorem HangAt.whole {D : E → Prop} {R : I.Clu → Prop} (h : G.HangAt D R) : G.HangAt D := by
  have R' (e) (he : G.IsThread e) (hn : ¬D e) := (((h.2.1.2 e he).1 hn).resolve_right (KeptBack.none e)).1
  obtain ⟨h1, h2, h3, h5, H, hr, ha, hw⟩ := id h
  refine ⟨h1, ⟨⟨fun _ _ _ => trivial, fun _ _ _ => ⟨fun hp => (no_prereq _ _ hp).elim, fun hp => (no_flight _ _ hp).elim⟩⟩,
    fun e he => ?_⟩, h3, h5, H, hr, ha, fun b hb _ => hw b hb (R' b (blocks_thread hb.2.1) hb.1)⟩
  refine ⟨fun hn => .inl ⟨trivial, h.held e he hn⟩, fun hw hd => ?_⟩
  exact (h2.2 e he).2 (.inl ⟨h2.1.1 e he hd, (hw.resolve_right (KeptBack.none e)).2⟩) hd

end Exec
end Lachesis
