import Kernels.FA4Causal.Globe

/-! # What touches the shared bytes beyond the barriers -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- An access of a shared byte that is no barrier's. -/
inductive At_ (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c p : Nat) (e : E) : Prop
  | handle {t x i j b} (hc : t.1.val = c) (hp : handleAt ≤ p ∧ p < handleAt + 4) (D : Do k q runs P ts F' H t x i j (.acc b) e) (ha : (∃ v, x.act = .handle ∧ j = 0 ∧ b = ⟨by_ c handleAt 4, .read .weak .ret v⟩) ∨ ∃ s n, x.act = .alloc s ∧ ln t = 0 ∧ j = 4 ∧ b = ⟨by_ c handleAt 4, .write .weak n⟩)
  | told {t x i n o v} (hc : t.1.val = c) (hx : x.act = .told n) (ho : o = answerAt ∨ o = answerAt + 8) (hp : o ≤ p ∧ p < o + 8) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c o 8, .read .weak .ret v⟩) e)
  | ld {t x i o v} (hc : t.1.val = c) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place (.ld o)) (hp : o (ln t) ≤ p ∧ p < o (ln t) + 4) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (o (ln t)) 4, .read .weak .ret v⟩) e)
  | st {t x i o} {v : Nat} (hc : t.1.val = c) (hx : x.act = .st o) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place (.st o)) (hp : o (ln t) ≤ p ∧ p < o (ln t) + 4) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (o (ln t)) 4, .write .weak v⟩) e)
  | stv {t x i o i'} {v : Nat} (hc : t.1.val = c) (hx : x.act = .stv o) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place (.stv o)) (hi : i' < 4) (hp : o (ln t) + 4 * i' ≤ p ∧ p < o (ln t) + 4 * i' + 4) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (o (ln t) + 4 * i') 4, .write .weak v⟩) e)
  | fill {t x i j op b b' i0 o o' y col row h b0} (hc : t.1.val = c) (hx : x.act = .load o o' y col row h b0) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place x.act) (hp : o ≤ p ∧ p < o + 16384) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hw : b.op.writes = true) (hf : sm c p ∈ b.fp)
  | send {t x i op b' i0 o col row h b0 s v} (hc : t.1.val = c) (hx : x.act = .store o col row h b0) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place x.act) (hp : o ≤ p ∧ p < o + 16384) (K : Work k q runs P ts F' H t x i 0 op ⟨s, .read .weak (.feed .src) v⟩ b' i0 e)
  | ask {t x i op b' i0 r} (hc : t.1.val = c) (hx : x.act = .ask) (hp : answerAt ≤ p ∧ p < answerAt + 16) (K : Work k q runs P ts F' H t x i 0 op ⟨by_ c answerAt 16, .write .weak r⟩ b' i0 e)
  | keys {t x i j op b b' i0 u s n o v} (hc : t.1.val = c) (hx : x.act = .scores u s n) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place x.act) (ho : o = qAt u ∨ o = kAt s) (hp : o ≤ p ∧ p < o + 32768) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hb : b = ⟨rowsOf c o n, .read .weak (.feed .src) v⟩)
  | vals {t x i j op b b' i0 u s n acc v} (hc : t.1.val = c) (hx : x.act = .sums u s n acc) (hd : Data_ k q c (world runs c) (wp t) (ln t) x.place x.act) (hp : kAt s ≤ p ∧ p < kAt s + 32768) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hb : b = ⟨colsOf c (kAt s) n, .read .weak (.feed .src) v⟩)

theorem spot2_rng {o r e y : Nat} (hr : r < 128) (he : e < 128) (hy : y < 2) : o ≤ spot2 o r e y ∧ spot2 o r e y < o + 32768 := by
  have := spot_lt hr (show e % 64 < 64 by omega) hy
  unfold spot2; omega
theorem rowsOf_rng {c o n p : Nat} (hn : n < 8) (h : sm c p ∈ rowsOf c o n) : o ≤ p ∧ p < o + 32768 := by
  unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨r, hr, e, he, y, hy, h⟩ := h
  rw [sm_eq, sm_eq] at h; cases h
  exact spot2_rng hr (by omega) hy
theorem colsOf_rng {c o n p : Nat} (hn : n < 8) (h : sm c p ∈ colsOf c o n) : o ≤ p ∧ p < o + 32768 := by
  unfold colsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨r, hr, e, he, y, hy, h⟩ := h
  rw [sm_eq, sm_eq] at h; cases h
  exact spot2_rng (by omega) hr hy

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p p' c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

/-- An entry's barrier lies among the barriers. -/
theorem sync_off (h : Came P ts F' t i x) {o : Nat} (ha : (∃ b, x.act = .wait o b) ∨ (∃ tx, x.act = .arrive o tx) ∨ x.act = .commit o ∨ (∃ n, x.act = .init o n) ∨ ∃ o0 y col row h b, x.act = .load o0 o y col row h b) : o % 8 = 0 ∧ (o < 240 ∨ o = 2336 ∨ o = 2344) := by
  have hoff {wd : Wd} (hb : wd.isBar = false) (hO : wd.Ok) : wd.off % 8 = 0 ∧ (wd.off < 240 ∨ wd.off = 2336 ∨ wd.off = 2344) := by
    obtain ⟨pl, h⟩ := wd.ini hb hO; exact ⟨(ini_off _ h).1, (ini_off _ h).2.1⟩
  have arr (hc : comes x.act = true) (hd : ∀ (wd : Wd) p, wd.Does p x.act → p < wd.mode.slots → wd.isBar = false ∧ o = wd.off) : o % 8 = 0 ∧ (o < 240 ∨ o = 2336 ∨ o = 2344) := by
    obtain ⟨wd, m, p, h3, h4⟩ := (W.ent_arrives h).all hc
    have h5 := h3.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w
    obtain ⟨h6, rfl⟩ := hd wd p h4 h5.2
    exact hoff h6 h5.1
  rcases ha with ⟨b, ha⟩ | ⟨tx, ha⟩ | ha | ⟨n, ha⟩ | ⟨o0, y, col, row, h', b, ha⟩
  · have hE := W.ent_waits h
    unfold WaitsAll at hE; rw [ha] at hE
    obtain ⟨wd, m, hb, h3⟩ := hE
    have h4 := h3.act hb; rw [ha] at h4; injection h4 with h4 _
    rw [h4]; exact hoff hb (h3.ok (W.wp_lt t))
  · rw [ha] at arr; exact arr rfl fun wd p h hp => ⟨(h.arrive hp).1, (h.arrive hp).2.1⟩
  · rw [ha] at arr; exact arr rfl fun wd p h hp => ⟨(h.commit hp).1, (h.commit hp).2.1⟩
  · have hF := W.ent_far h
    unfold Far at hF; rw [ha] at hF
    exact ⟨(ini_off _ hF.2.2).1, (ini_off _ hF.2.2).2.1⟩
  · rw [ha] at arr; exact arr rfl fun wd p h hp => ⟨(h.load hp).1, (h.load hp).2.1⟩

theorem at_ (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) (hp : 240 ≤ p) (hp' : p < 2336 ∨ 2352 ≤ p) : At_ k q runs P ts F' H c p e := by
  have by_in {c' o n : Nat} (h : sm c p ∈ by_ c' o n) : c' = c ∧ o ≤ p ∧ p < o + n := by
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 h; rw [sm_eq, sm_eq] at h; cases h; exact ⟨rfl, h1, h2⟩
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm ⊢
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨-, -, h⟩ | h | h
    · have hs := D.seen.choose_spec
      have hD := W.data hs.came
      have hoff := fun o => W.sync_off hs.came (o := o)
      generalize hx : x.act = a at hA hD hoff
      cases hA with
      | meetA | meetW | barA | barW | wg | room | relinq | free => simp [sm_eq] at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rw [sm_eq] at h; cases h
      | handleW hl0 => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .handle rfl h1 D (.inr ⟨_, _, hx, hl0, rfl, rfl⟩)
      | handle => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .handle rfl h1 D (.inl ⟨_, hx, rfl, rfl⟩)
      | init => obtain ⟨hc, h1⟩ := by_in hl'; have := hoff _ (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))); omega
      | test | wait => obtain ⟨hc, h1⟩ := by_in hl'; have := hoff _ (.inl ⟨_, rfl⟩); omega
      | arrive => obtain ⟨hc, h1⟩ := by_in hl'; have := hoff _ (.inr (.inl ⟨_, rfl⟩)); omega
      | told ho => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .told rfl hx ho h1 D
      | ld => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .ld rfl (hD rfl) h1 D
      | st => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .st rfl hx (hD rfl) h1 D
      | stv hi' => obtain ⟨hc, h1⟩ := by_in hl'; subst hc; exact .stv rfl hx (hD rfl) hi' h1 D
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j' _ hj'); rw [sm_eq] at h; cases h
    · obtain ⟨v, -, j', -, h⟩ := h _ hl'; simp [sm_eq] at h
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h _ hl'; simp [sm_eq] at h
  | unit i0 b' =>
    have hl' : sm c p ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h _ hl'; simp [sm_eq] at h
    have hlb : sm c p ∈ b.fp := hK.fp ▸ hl'
    have hs := hK.issue.seen.choose_spec
    have hD := W.data hs.came
    have hoff := fun o => W.sync_off hs.came (o := o)
    have hA := hK.acc
    generalize hx : x.act = a at hA hD hoff
    cases hA with
    | loadR hm =>
      obtain ⟨_, _, _, h⟩ := hm.source _ hlb
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h.2.2.2.2; rw [sm_eq] at h; cases h
    | loadW hm => obtain ⟨hc, h1⟩ := by_in ((hm.whole _).1 (.inl hlb)); subst hc; exact .fill rfl hx (hx ▸ hD rfl) h1 hK rfl hlb
    | loadZ hm => obtain ⟨hc, h1⟩ := by_in ((hm.whole _).1 (.inr hlb)); subst hc; exact .fill rfl hx (hx ▸ hD rfl) h1 hK rfl hlb
    | loadS => obtain ⟨hc, h1⟩ := by_in hlb; have := hoff _ (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)))); omega
    | commit => obtain ⟨hc, h1⟩ := by_in hlb; have := hoff _ (.inr (.inr (.inl rfl))); omega
    | askS => obtain ⟨hc, h1⟩ := by_in hlb; simp only [answered] at h1; omega
    | askW => obtain ⟨hc, h1⟩ := by_in hlb; subst hc; exact .ask rfl hx h1 hK
    | storeR hm => obtain ⟨hc, h1⟩ := by_in (hm.source _ hlb); subst hc; exact .send rfl hx (hx ▸ hD rfl) h1 hK
    | storeW hm =>
      obtain ⟨r0, e0, y0, -, -, -, -, -, -, h⟩ := (hm.place _).1 hlb
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h; rw [sm_eq] at h; cases h
    | tcld | tcst => simp [sm_eq] at hlb
    | @scores u s n j U a hU ha =>
      have hd := hD rfl
      have hn : n < 8 := by generalize x.place = pl at hd; cases hd; assumption
      have cta {o : Nat} (h : sm c p ∈ rowsOf t.1 o n) : t.1.val = c := by
        unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨r, hr, e, he, y, hy, h⟩ := h; rw [sm_eq, sm_eq] at h; cases h; rfl
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · have hc := cta hlb; subst hc; exact .keys rfl hx (hx ▸ hd) (.inl rfl) (rowsOf_rng hn hlb) hK rfl
      · have hc := cta hlb; subst hc; exact .keys rfl hx (hx ▸ hd) (.inr rfl) (rowsOf_rng hn hlb) hK rfl
      · obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h
      · obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h
    | @sums u s n acc j U a hU ha =>
      have hd := hD rfl
      have hn : n < 8 := by generalize x.place = pl at hd; cases hd; assumption
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · unfold probOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, hr, e, he, h⟩ := hlb; rw [sm_eq] at h; cases h
      · have hc : t.1.val = c := by
          have h := hlb
          unfold colsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
          obtain ⟨r, hr, e, he, y, hy, h⟩ := h; rw [sm_eq, sm_eq] at h; cases h; rfl
        subst hc; exact .vals rfl hx (hx ▸ hd) (colsOf_rng hn hlb) hK rfl
      · obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h
      · obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h

omit W in
theorem outAt_rng {u r i : Nat} (hu : u < 2) (hr : r < 128) (hi : i < 16) : outAt_ u ≤ pieceAt u r i ∧ pieceAt u r i + 16 ≤ outAt_ u + 32768 := by
  have h1 : (i % 8) ^^^ (r % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold pieceAt; generalize (i % 8) ^^^ (r % 8) = y at h1; omega

/-- Below the staging only words are loaded and stored. -/
theorem at_low (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) (hp : 284 ≤ p ∧ p < 2332) :
    (∃ t x i o v, t.1.val = c ∧ Data_ k q c (world runs c) (wp t) (ln t) x.place (.ld o) ∧ (o (ln t) ≤ p ∧ p < o (ln t) + 4) ∧ Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (o (ln t)) 4, .read .weak .ret v⟩) e) ∨
    ∃ t x i o, ∃ v : Nat, t.1.val = c ∧ x.act = .st o ∧ Data_ k q c (world runs c) (wp t) (ln t) x.place (.st o) ∧ (o (ln t) ≤ p ∧ p < o (ln t) + 4) ∧ Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (o (ln t)) 4, .write .weak v⟩) e := by
  cases W.at_ hi hm hl (by omega) (.inl (by omega)) with
  | handle _ h => simp only [handleAt] at h; omega
  | told _ _ ho h => rcases ho with rfl | rfl <;> simp only [answerAt] at h <;> omega
  | ask _ _ h => simp only [answerAt] at h; omega
  | @stv t x i o i' v hc _ hd _ h =>
    generalize x.place = pl at hd
    cases hd with | @piece t0 u i hw ht hu hi => have := pieceAt_ge u (rowOf (wp t) (ln t)) i; dsimp only at h; omega
  | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd <;> simp only [qAt, kAt] at h <;> omega
  | @send t x i op b' i0 o col row h' b0 s v hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd; simp only [outAt_] at h; omega
  | keys _ _ _ ho h => rcases ho with rfl | rfl <;> simp only [qAt, kAt] at h <;> omega
  | vals _ _ _ h => simp only [kAt] at h; omega
  | @ld t x i o v hc hd h D => exact .inl ⟨t, x, i, o, v, hc, hd, h, D⟩
  | @st t x i o v hc hx hd h D => exact .inr ⟨t, x, i, o, v, hc, hx, hd, h, D⟩

/-- In the output's staging pieces are laid out, and tiles sent. -/
theorem at_out (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) (hp : 3072 ≤ p ∧ p < 68608) :
    (∃ t x i, ∃ t0 u i' j', ∃ v : Nat, t.1.val = c ∧ (∃ o, x.act = .stv o) ∧ (8 ≤ wp t ∧ wp t < 12) ∧ t0 < (world runs c).T ∧ u < 2 ∧ i' < 16 ∧ j' < 4 ∧ x.place = (t0 + 1, (world runs c).n k q c t0, 50 * u + 8 + 3 * (i' / 2) + i' % 2) ∧ (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j' ≤ p ∧ p < pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j' + 4) ∧
        Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j') 4, .write .weak v⟩) e) ∨
    ∃ t x i op b' i0 s v, ∃ t0 u v', t.1.val = c ∧ wp t = 13 ∧ t0 < (world runs c).T ∧ u < 2 ∧ v' < 2 ∧ x.place = (t0 + 1, 0, 4 * u + 1 + v') ∧ (outAt_ u + 16384 * v' ≤ p ∧ p < outAt_ u + 16384 * v' + 16384) ∧
      (∃ col row h b, x.act = .store (outAt_ u + 16384 * v') col row h b) ∧ Work k q runs P ts F' H t x i 0 op ⟨s, .read .weak (.feed .src) v⟩ b' i0 e := by
  cases W.at_ hi hm hl (by omega) (.inr (by omega)) with
  | handle _ h => simp only [handleAt] at h; omega
  | told _ _ ho h => rcases ho with rfl | rfl <;> simp only [answerAt] at h <;> omega
  | ask _ _ h => simp only [answerAt] at h; omega
  | @stv t x i o i' v hc hx hd hi' h D =>
    generalize hpl : x.place = pl at hd
    cases hd with | @piece t0 u i2 hw ht hu hi2 => exact .inl ⟨t, x, i, t0, u, i2, i', v, hc, ⟨_, hx⟩, hw, ht, hu, hi2, hi', hpl, h, D⟩
  | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd <;> simp only [qAt, kAt] at h <;> omega
  | @send t x i op b' i0 o col row h' b0 s v hc hx hd h hK =>
    have hx' := hx
    rw [hx] at hd; generalize hpl : x.place = pl at hd
    cases hd with | @store t0 u v' hw ht hu hv => exact .inr ⟨t, x, i, op, b', i0, s, v, t0, u, v', hc, hw, ht, hu, hv, hpl, h, ⟨_, _, _, _, hx'⟩, hK⟩
  | keys _ _ _ ho h => rcases ho with rfl | rfl <;> simp only [qAt, kAt] at h <;> omega
  | vals _ _ _ h => simp only [kAt] at h; omega
  | @ld t x i o v hc hd h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd <;> simp only [scaleAt, maxAt, rowOf] at h <;> omega
  | @st t x i o v hc _ hd h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd <;> simp only [scaleAt, maxAt, rowOf] at h <;> omega

/-- In the inputs' staging tiles are filled, and multiplied. -/
theorem at_in (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) (hp : 68608 ≤ p) :
    (∃ t x i j op b b' i0 o o' y col row h b0, t.1.val = c ∧ x.act = .load o o' y col row h b0 ∧ Data_ k q c (world runs c) (wp t) (ln t) x.place x.act ∧ (o ≤ p ∧ p < o + 16384) ∧ Work k q runs P ts F' H t x i j op b b' i0 e ∧ b.op.writes = true ∧ sm c p ∈ b.fp) ∨
    (∃ t x i j op b b' i0 u s n o v, t.1.val = c ∧ x.act = .scores u s n ∧ Data_ k q c (world runs c) (wp t) (ln t) x.place x.act ∧ (o = qAt u ∨ o = kAt s) ∧ (o ≤ p ∧ p < o + 32768) ∧ Work k q runs P ts F' H t x i j op b b' i0 e ∧ b = ⟨rowsOf c o n, .read .weak (.feed .src) v⟩) ∨
    ∃ t x i j op b b' i0 u s n acc v, t.1.val = c ∧ x.act = .sums u s n acc ∧ Data_ k q c (world runs c) (wp t) (ln t) x.place x.act ∧ (kAt s ≤ p ∧ p < kAt s + 32768) ∧ Work k q runs P ts F' H t x i j op b b' i0 e ∧ b = ⟨colsOf c (kAt s) n, .read .weak (.feed .src) v⟩ := by
  cases W.at_ hi hm hl (by omega) (.inr (by omega)) with
  | handle _ h => simp only [handleAt] at h; omega
  | told _ _ ho h => rcases ho with rfl | rfl <;> simp only [answerAt] at h <;> omega
  | ask _ _ h => simp only [answerAt] at h; omega
  | @stv t x i o i' v hc hx hd hi' h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd with | @piece t0 u i hw ht hu hi => have := outAt_rng hu (show rowOf (wp t) (ln t) < 128 by unfold rowOf; omega) hi; unfold outAt_ at this; dsimp only at h; omega
  | @send t x i op b' i0 o col row h' b0 s v hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd; simp only [outAt_] at h; omega
  | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h hK hw hf => exact .inl ⟨t, x, i, j, op, b, b', i0, o, o', y, col, row, h', b0, hc, hx, hd, h, hK, hw, hf⟩
  | @keys t x i j op b b' i0 u s n o v hc hx hd ho h hK hb => exact .inr (.inl ⟨t, x, i, j, op, b, b', i0, u, s, n, o, v, hc, hx, hd, ho, h, hK, hb⟩)
  | @vals t x i j op b b' i0 u s n acc v hc hx hd h hK hb => exact .inr (.inr ⟨t, x, i, j, op, b, b', i0, u, s, n, acc, v, hc, hx, hd, h, hK, hb⟩)
  | @ld t x i o v hc hd h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd <;> simp only [scaleAt, maxAt, rowOf] at h <;> omega
  | @st t x i o v hc _ hd h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd <;> simp only [scaleAt, maxAt, rowOf] at h <;> omega
end Play
end Lachesis.FA4Causal
