import Kernels.MegaMhc.Streams

/-! # A counter over all launches

The additions to the counter `m` in all launches of a run are a `Balance` (`Ways.balance`): each launch that uses the word fills each of its seats once, and before a later launch comes to it. So where every launch that touched it is whole the word ends at zero (`Ways.word_last`), and there is no race on it (`Ways.count_atomic`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {S : Launches} {X : Run S} (W : Ways X)

theorem Ways.thread (κ : Fin S.launches.length) {b w l : Nat} (hb : b < 148) (hw : w < 24) (hl : l < 32) : ∃ u : Threads S, u.1 = κ ∧ (W.who u).b = b ∧ (W.who u).w = w ∧ (W.who u).l = l := by
  have h1 : S.launches[κ].ℓ.nthreads = 768 := (X.setup κ).nthreads
  have h2 : S.launches[κ].ℓ.nctas = 148 := (X.setup κ).nctas
  refine ⟨⟨κ, ⟨b, by omega⟩, ⟨32 * w + l, by omega⟩⟩, rfl, ?_, ?_, ?_⟩
  · rw [W.isB]
  · rw [W.isW]; change (32 * w + l) / 32 = w; omega
  · rw [W.isL]; change (32 * w + l) % 32 = l; omega

/-- What the numbers say a thread adds, it has a step for. -/
theorem Ways.counting_of {u : Threads S} {a : Spot} {j o : Nat} {c : Which} (h : (W.who u).Told a j o c) :
    ∃ j' a', j' + (W.who u).skip = j ∧ W.Counting u j' a' o c ∧ c.word (W.who u) a' = c.word (W.who u) a ∧ (W.who u).seat a' c = (W.who u).seat a c := by
  obtain ⟨x, hx, ⟨h3, h4⟩, h5⟩ := h.tells (W.fits u)
  have hs : (W.who u).skip ≤ 1 := W.skip_le u
  have hj := h.turn.1
  have ej : j - (W.who u).skip + (W.who u).skip = j := by omega
  have hx' : W.tag u (j - (W.who u).skip) = some x := by unfold Guide.tag; rw [ej]; exact hx
  exact ⟨j - (W.who u).skip, x.2, ej, ⟨Who.told (Who.at_of (W.fits u).w hx') h5, x.1, hx', h5⟩, h3, h4⟩

/-- **Each seat of a word that a launch uses has a step to fill it.** -/
theorem Ways.filler {κ : Fin S.launches.length} {m p : Nat} (hm : Tile (rowsAt S κ) m) (hp : p ≤ ones (rowsAt S κ) m) :
    ∃ (u : Threads S) (j : Nat) (a : Spot) (o : Nat) (c : Which), u.1 = κ ∧ W.Counting u j a o c ∧ c.word (W.who u) a = m ∧ (W.who u).seat a c = p := by
  have rows : ∀ u : Threads S, u.1 = κ → (W.who u).rows = rowsAt S κ := fun u h => by subst h; rw [W.rows_eq, rowsAt_eq]
  have key : ∀ u : Threads S, u.1 = κ → (∃ a j o c, (W.who u).Told a j o c ∧ c.word (W.who u) a = m ∧ (W.who u).seat a c = p) →
      ∃ (u : Threads S) (j : Nat) (a : Spot) (o : Nat) (c : Which), u.1 = κ ∧ W.Counting u j a o c ∧ c.word (W.who u) a = m ∧ (W.who u).seat a c = p := by
    rintro u hu ⟨a, j, o, c, h, h1, h2⟩
    obtain ⟨j', a', -, h3, h4, h5⟩ := W.counting_of h
    exact ⟨u, j', a', o, c, hu, h3, h4.trans h1, h5.trans h2⟩
  obtain ⟨u0, hu0, -⟩ := W.thread κ (b := 0) (w := 0) (l := 0) (by omega) (by omega) (by omega)
  obtain ⟨b, hb, w, hw, ⟨l, hl, h⟩ | h⟩ := Who.seat_there (rows u0 hu0 ▸ (W.fits u0).rows) hm hp
  · obtain ⟨u, h1, h2, h3, h4⟩ := W.thread κ hb hw hl
    exact key u h1 (h _ (rows u h1) h2 h3 h4)
  · obtain ⟨u, h1, h2, h3, h4⟩ := W.maker_there (κ := κ) ⟨b, lt_of_lt_of_eq hb (X.setup κ).nctas.symm⟩ hw
    exact key u h1 (h _ (rows u h1) ((W.isB u).trans h2) h3 h4)

theorem space_gl {k : Job} {b : Buf} {o : Nat} : k.prog.space (gl k b o) = .global := by
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim .global (fun g => g.d.V.spaceOf (.heap (buffers.idxOf b) o)) = _
  rw [Option.bind_some, List.getElem?_eq_getElem k.κ.isLt]; rfl

/-- **An access of a counter**: whole, at `.gpu` scope, on the one device, at the one address. -/
structure On (X : Run S) (m : Nat) (e : X.E) : Prop where
  scope : X.H.scope? e = some .gpu
  gen : X.H.proxy e = .generic
  fp : X.H.fp e = cntw S m
  far : ∀ i a, X.H.ev e = .unit i a → ∀ l ∈ a.fp, X.H.space l ≠ .shared
  plain : X.H.Plain e
  at_ : ∃ u : Threads S, X.H.thOf e = some u ∧ X.H.address e = (sid S).host.address (glw ⟨S, u.1⟩ .counters (128 * m) 4)

theorem cnt_address (X : Run S) : ∃ s, ∀ (κ : Fin S.launches.length) (m : Nat), (sid S).host.address (glw ⟨S, κ⟩ .counters (128 * m) 4) = some s := by
  obtain ⟨ds, -, h2, -⟩ := id X.hosted
  obtain ⟨state, hc⟩ := h2.2
  refine ⟨state, fun κ m => ?_⟩
  have C := hc _ _ (List.getElem?_eq_getElem κ.isLt)
  obtain ⟨A, h1, h2, -⟩ := (X.setup κ).buffer .counters
  have h3 : (glw ⟨S, κ⟩ .counters (128 * m) 4).head? = some ((some κ.val, .heap 0 (128 * m)) : Loc) := rfl
  unfold HostProgram.address
  rw [h3]
  change some ((match (some κ.val).bind (S.launches[·]?) with
    | some g => (((none, .heap (g.memory 0) (128 * m)) : Loc), (g.ℓ.allocs[0]?).elim ((g.multi[0 - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base))
    | none => ((some κ.val, .heap 0 (128 * m)), 0)).2) = some state
  rw [Option.bind_some, List.getElem?_eq_getElem κ.isLt]
  dsimp only
  rw [show (S.launches[κ.val]).ℓ.allocs[0]? = some A from h1]
  exact congrArg some (h2.trans C.work.2.2)

variable {W} in
theorem On.device {m : Nat} {e : X.E} (h : On X m e) : X.H.deviceOf e = 0 := by
  obtain ⟨u, h1, -⟩ := h.at_
  unfold Exec.deviceOf
  rw [Run.launchAt h1 h.far]
  change ((some u.1.val).bind (S.launches[·]?)).elim 0 (·.device) = 0
  rw [Option.bind_some, List.getElem?_eq_getElem u.1.isLt]
  exact (X.setup u.1).call.choose_spec.device.1

/-- **Any two are morally strong.** -/
theorem On.strong {m : Nat} {a b : X.E} (ha : On X m a) (hb : On X m b) : X.H.MorallyStrong a b := by
  obtain ⟨s, hs⟩ := cnt_address X
  obtain ⟨u, -, h1⟩ := ha.at_
  obtain ⟨v, -, h2⟩ := hb.at_
  exact gpu_strong ha.scope hb.scope (ha.device.trans hb.device.symm) ha.gen hb.gen (fun l => by unfold Exec.In; rw [ha.fp, hb.fp]) (by rw [h1, h2, hs, hs])

theorem Add.on {u : Threads S} {i m amt : Nat} {red : Bool} {e : X.E} (h : Add X u i m amt e red) : On X m e := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h.adds
  refine ⟨h3, h2, h4, ?_, ?_, u, h5, ?_⟩
  · intro i a he l hl
    cases h with
    | own h => rw [h] at he; cases he
    | unit h0 h =>
      rw [h] at he; cases he
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      rw [X.he.space, show S.prog.space _ = _ from space_gl (k := ⟨S, u.1⟩)]; decide
  · cases h with
    | own h => exact ⟨by simp [Exec.tcgen05, h], by simp [Exec.issueOf, h]⟩
    | unit h0 h => exact ⟨by simp [Exec.tcgen05, h], fun i hi => by
        obtain rfl : _ = i := by simpa [Exec.issueOf, h] using hi
        exact ⟨by simp [Exec.tcgen05, h0, AsyncOp.tcgen05, AsyncOp.committed], by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR, Upd.obj]⟩⟩
  · cases h with
    | own h => exact Exec.address_own h
    | unit h0 h => simp [Exec.address, h]

variable {W} in
theorem Ways.Fills.on {κ m p : Nat} {e : X.E} (h : W.Fills κ m p e) : On X m e := by
  obtain ⟨u, i, red, -, h⟩ := h.add; exact h.on

/-- The additions to the word are finitely many. -/
theorem Ways.fills_finite (m : Nat) : {e | ∃ κ p, W.Fills κ m p e}.Finite := by
  refine Set.Finite.subset (s := ⋃ x ∈ (↑(Finset.range S.launches.length ×ˢ Finset.range 45) : Set (Nat × Nat)), {e | W.Fills x.1 m x.2 e}) ?_ ?_
  · exact (Finset.finite_toSet _).biUnion fun x _ => Set.Subsingleton.finite fun a ha b hb => Fills.one ha hb
  · rintro e ⟨κ, p, h⟩
    have := h.bound
    have := ones_ge (rows := rowsAt S κ) (m := m)
    exact Set.mem_biUnion (x := (κ, p)) (by simp; omega) h
noncomputable def Ways.adders (m : Nat) : Finset X.E := (W.fills_finite m).toFinset
theorem Ways.mem_adders {m : Nat} {e : X.E} : e ∈ W.adders m ↔ ∃ κ p, W.Fills κ m p e := by simp [Ways.adders]
open Classical in
/-- What an addition adds. -/
noncomputable def Ways.adding (m : Nat) (e : X.E) : Nat := if h : ∃ κ p, W.Fills κ m p e then share (ones (rowsAt S h.choose) m) h.choose_spec.choose else 0
variable {W} in
theorem Ways.Fills.adding {κ m p : Nat} {e : X.E} (h : W.Fills κ m p e) : W.adding m e = share (ones (rowsAt S κ) m) p := by
  have ex : ∃ κ p, W.Fills κ m p e := ⟨κ, p, h⟩
  unfold Ways.adding
  rw [dite_eq_left ex]
  obtain ⟨e1, e2⟩ := h.same ex.choose_spec.choose_spec
  exact congrArg₂ (fun κ p => share (ones (rowsAt S κ) m) p) e1.symm e2.symm

/-- **An earlier launch that used the word is whole before a later one comes to it.** -/
theorem Ways.before_whole {κ m p : Nat} {a b : X.E} (ha : W.Fills κ m p a) {u : Threads S} (hκ : κ < u.1.val) {i : Nat} (hb : X.From b u i) (hi : W.clear u ≤ i) (on : On X m b) :
    Whole (fun κ p e => W.Fills κ m p e) (fun κ => ones (rowsAt S κ) m) κ fun a => a ≠ b ∧ X.H.Cause a b := by
  intro p' hp'
  obtain ⟨h1, h2, -⟩ := ha.bound
  obtain ⟨v, j, a', o, c, hv, hc, rfl, rfl⟩ := W.filler (κ := ⟨κ, h1⟩) h2 hp'
  obtain rfl : v.1.val = κ := by rw [hv]
  obtain ⟨i0, k, z, h0⟩ := hb.step
  obtain ⟨e, he, -⟩ := W.left_there (W.ended hκ h0 hi) hc
  obtain ⟨v', i', red, hv', ha'⟩ := he.add
  exact ⟨e, he, W.after (v := v') (hv'.trans_lt hκ) ha'.adds.2.2.2.2.1 hb hi on.plain on.gen on.far⟩

variable {W} in
theorem Ways.Fills.past {κ m p : Nat} {e : X.E} (h : W.Fills κ m p e) : ∃ u i, u.1.val = κ ∧ X.From e u i ∧ W.clear u ≤ i := by
  obtain ⟨u, j, a, o, c, h1, h2, -, -, h5, -⟩ := h
  refine ⟨u, _, h1, h5, Nat.le_add_right_of_le (Route.base_mono _ ?_)⟩
  have := h2.told.turn.1; omega

theorem count_init (X : Run S) {m : Nat} (hm : m < 32768) {w : X.E} {l : Loc} (hw : X.H.IsInit w) (hl : l ∈ cntw S m) (hin : X.H.In w l) : Wrote X.H (cntw S m) 0 w l := by
  obtain ⟨l', v, he⟩ := hw
  obtain rfl : l' = l := by have : l ∈ X.H.fp w := hin; simpa [Exec.fp, he, eq_comm] using this
  obtain ⟨q, hq, rfl⟩ := mem_cntw.1 hl
  have κ : Fin S.launches.length := ⟨0, List.length_pos_of_ne_nil (by obtain ⟨_, -, -, h, -⟩ := id X.hosted; exact h)⟩
  have hv := X.he.initial_value he
  rw [show S.prog.init (none, .heap 0 (128 * m + q)) = .num 0 from (X.setup κ).init_counters (by omega)] at hv
  subst hv
  exact Wrote.init he fun i _ => by simp [bits]

theorem Ways.count_tally {m : Nat} (hm : m < 32768) : Tally X.H (cntw S m) (W.adders m) (W.adding m) 0 := by
  refine Tally.host X.ha (by simp [cntw]) ?_ (by norm_num) (fun w l ww hl iw => ?_) (fun w l h1 h2 h3 => count_init X hm h1 h2 h3) (fun a ha => ?_) fun a ha b hb => ?_
  · intro l hl; obtain ⟨q, hq, rfl⟩ := mem_cntw.1 hl; rw [X.he.space]; rfl
  · by_cases hi : X.H.IsInit w
    · exact .inr hi
    · exact .inl (W.mem_adders.2 (W.count_write hi ww hl iw))
  · obtain ⟨κ, p, h⟩ := W.mem_adders.1 ha
    obtain ⟨u, i, red, rfl, h1⟩ := h.add
    rw [h.adding, rowsAt_eq]; exact h1.adds.1
  · obtain ⟨κ, p, h⟩ := W.mem_adders.1 ha
    obtain ⟨κ', p', h'⟩ := W.mem_adders.1 hb
    exact (h.on.strong h'.on).atomic

/-- **The additions of all launches to one counter.** -/
theorem Ways.balance {m : Nat} (hm : m < 32768) : Balance X.H (cntw S m) (W.adders m) (W.adding m) (fun κ p e => W.Fills κ m p e) (fun κ => ones (rowsAt S κ) m) where
  tally := W.count_tally hm
  mem a := W.mem_adders
  bound h := h.bound.2.2
  small := by intro j _ _ _; have := ones_ge (rows := rowsAt S j) (m := m); omega
  unique h h' := h.one h'
  same h h' := h.same h'
  amount h := h.adding
  earlier := by
    intro i j p r a b hij ha hb
    obtain ⟨u, i', rfl, h1, h2⟩ := hb.past
    intro p' hp'
    obtain ⟨c, hc, h3⟩ := W.before_whole ha hij h1 h2 hb.on p' hp'
    exact ⟨c, hc, (W.count_tally hm).co_of X.ha (W.mem_adders.2 ⟨_, _, hc⟩) (W.mem_adders.2 ⟨_, _, hb⟩) (.inl h3)⟩
end
end Lachesis.MegaMhc
