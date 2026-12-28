import Kernels.MegaMhc.Buffers

/-! # Each byte that a launch writes has one writer, and who counts

`Ways.writers`: two writes of one byte of a buffer other than the counters are of one step of one thread, except in `y`, where a split's copy and a ticket's normalization may both write a byte, and two tickets of one task. `Ways.count` says which lines touch the counters. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The leg of a ticket. -/
def Tag.ticks : Tag → Bool
  | .tick .. => true
  | _ => false

def Box.same : Box → Box → Bool
  | .big k z, .big k' z' => Nat.beq k k' && z == z'
  | _, _ => false
/-- Two places that a leg writes at one address. -/
def Place.same : Place → Place → Bool
  | .gl true _ a, .gl true _ a' => decide (a = a')
  | .save b _ y, .save b' _ y' => decide (b = b') && y.same y'
  | _, _ => false
noncomputable def Item.stores (it : Item) : Bool := match it.place with
  | some (.gl true ..) | some (.save ..) => true
  | _ => false
/-- A leg writes at one address once. -/
noncomputable def Tag.once (t : Tag) : Bool :=
  let l := t.log.items.filter Item.stores
  l.all fun it => l.all fun it' => (match it.place, it'.place with | some p, some p' => !p.same p' | _, _ => true) || Nat.beq it.o it'.o
set_option maxRecDepth 100000 in
theorem once_ok : (Tag.all.all Tag.once) = true := by decide +kernel

/-- The lines that store in a buffer, not counting. -/
theorem heap_stores {u : Who} {t : Tag} {n : Nat} {g : Glo} (h : (true, n, g) ∈ t.heap) (hc : g.buf u ≠ .counters) :
    (∃ el last q, t = .coef el last q ∧ n = 4 ∧ ∃ i < 2, g = .preSquare i) ∨
    (∃ w el q last, t = .drain w el q false last ∧ n = 4 ∧ g = .square) ∨
    (∃ w el q h' last, t = .drain w el q h' last ∧ n = 8 ∧ ∃ i < 2, ∃ m < 3, g = .product i m) ∨
    (∃ last, t = .tokE false last ∧ n = 4 ∧ g = .new) ∨
    ∃ p c, t = .tick p c ∧ n = 16 ∧ ∃ m < partLen p, ∃ two, g = .out (partAt p) m two := by
  cases t <;> simp only [Tag.heap, List.not_mem_nil] at h
  case mix on => cases on <;> simp at h; obtain ⟨-, rfl⟩ := h; exact (hc rfl).elim
  case norm on => cases on <;> simp at h; obtain ⟨-, rfl⟩ := h; exact (hc rfl).elim
  case mixR c => simp at h; obtain ⟨_, _, -, rfl⟩ := h; exact (hc rfl).elim
  case normR c => simp at h; obtain ⟨_, _, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h <;> exact (hc rfl).elim
  case coef el last q =>
    simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨_, _, _, rfl, rfl, 0, by omega, rfl⟩
    · exact .inl ⟨_, _, _, rfl, rfl, 1, by omega, rfl⟩
    · exact (hc rfl).elim
  case drain w el q h' last =>
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · split at h <;> simp at h
      next h0 => obtain ⟨rfl, rfl⟩ := h; exact .inr (.inl ⟨w, el, q, last, by simpa using h0, rfl, rfl⟩)
    · split at h <;> simp at h
      obtain ⟨-, rfl⟩ := h; exact (hc rfl).elim
    · obtain ⟨i, h2, h⟩ := List.mem_flatMap.1 h
      obtain ⟨m, h3, h⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, i, List.mem_range.1 h2, m, List.mem_range.1 h3, rfl⟩))
  case tok c one =>
    exfalso
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ((h | h) | h) | h
    · cases h.1
    · split at h <;> simp at h
    · split at h <;> simp at h
    · simp at h
  case tokE h' last => cases h' <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact .inr (.inr (.inr (.inl ⟨_, rfl, rfl, rfl⟩)))
  case tick p c =>
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at h
    rcases h with (h | h) | h
    · cases h.1
    · split at h <;> simp at h
    · obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h; simp at h
      · refine .inr (.inr (.inr (.inr ⟨_, _, rfl, ?_⟩)))
        rcases List.mem_cons.1 h with h | h
        · simp only [Prod.mk.injEq] at h
          exact ⟨h.2.1, m, List.mem_range.1 hm, _, h.2.2⟩
        · split at h <;> simp at h
          exact ⟨h.1, m, List.mem_range.1 hm, _, h.2⟩

/-- No line writes a buffer that the launch only reads. -/
theorem HeapUse.written {u : Who} {rows : Nat} {x : Tag × Spot} {p : Place} {b : Buf} {o : Nat} (h : HeapUse u rows x p true b o) :
    b = .counters ∨ b = .scratch ∨ b = .newPre ∨ b = .newPost ∨ b = .newComb ∨ b = .newResidual ∨ b = .y := by
  rcases h with @⟨n, g, v, hg, -, -, rfl, -⟩ | ⟨-, -, -, hw, -, -, -⟩ | ⟨-, -, hw, -, -⟩ | ⟨ht, -, -, -, -⟩
  · by_cases hc : g.buf u = .counters
    · exact .inl hc
    · rcases heap_stores hg hc with ⟨_, _, _, -, -, _, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, _, -, -, _, -, _, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨_, _, -, -, _, -, _, rfl⟩ <;> simp only [Glo.buf]
      all_goals first | (simp; done) | (split_ifs <;> simp; done)
  · cases hw
  · cases hw
  · obtain ⟨t, a⟩ := x; cases ht <;> simp

/-- What two threads of one launch have in common, and that a warp elects one lane. -/
structure Fellows (u u' : Who) : Prop where
  rows : u.rows = u'.rows
  iters : u.iters = u'.iters
  el : u.b = u'.b → u.w = u'.w → u.el = true → u'.el = true → u.l = u'.l

/-- How two writes of a byte may be two: a ticket's normalization of what a split copied, or the same line of two tickets of one task. -/
inductive Twice (u u' : Who) (x x' : Tag × Spot) (p p' : Place) : Prop
  | after (h : x.1.ticks = true) (h' : x'.1.ticks = false)
  | before (h : x.1.ticks = false) (h' : x'.1.ticks = true)
  | again (h : x.1.ticks = true) (h' : x'.1.ticks = true) (task : u.task x.2.tk = u'.task x'.2.tk) (lane : u.l = u'.l) (place : p = p')

theorem splits_same {u u' : Who} (f : u.Fits) (f' : u'.Fits) {s s' : Nat} (h : u.b + 148 * s = u'.b + 148 * s') : u.b = u'.b ∧ s = s' := by
  have := f.b; have := f'.b; omega

theorem big_at {rows k d v o : Nat} {b : Buf} (hk : k < 4) (z : Bool) (hb : b = if z then .newResidual else .y) (hv : v < b.box) {c : Nat} (h : b.at rows ((Box.big k z).coords c d) v = some o) :
    if z then (o / 128 % 80 = k + 4 * (d % 20) ∧ o / 40960 / 64 = d / 20) else (o / 128 % 80 = k + 4 * (d % 20) ∧ o / 10240 / 64 = d / 20) := by
  cases z
  · simp only [Bool.false_eq_true, ite_false] at hb ⊢
    subst hb
    simp only [Box.coords, Bool.false_eq_true, ite_false, at_y, at_x] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    simp only [Buf.box] at hv
    omega
  · simp only [ite_true] at hb ⊢
    subst hb
    simp only [Box.coords, ite_true, at_newResidual, at_residual] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    simp only [Buf.box] at hv
    omega

/-- What a write is, in numbers. -/
inductive Writes (u : Who) (j : Nat) (x : Tag × Spot) (p : Place) (b : Buf) (o : Nat) : Prop
  | square (s v : Nat) (hx : x.1.ticks = false) (hw : 12 ≤ u.w ∧ u.w < 16) (hl : u.l < 16) (hs : u.b + 148 * s < 20 * u.tiles) (hj : j = 7 + s) (hb : b = .scratch) (hv : v < 4)
      (ho : o = 122880 * u.tiles + 256 * (u.b + 148 * s) + 4 * (16 * (u.w % 4) + u.l) + v) (hp : p = .gl true 4 Glo.square.term)
  | product (s i m v : Nat) (hx : x.1.ticks = false) (hw : 12 ≤ u.w ∧ u.w < 16) (hi : i < 2) (hm : m < 3) (hs : u.b + 148 * s < 20 * u.tiles) (hj : j = 7 + s) (hb : b = .scratch) (hv : v < 8)
      (ho : o = 6144 * (u.b + 148 * s) + 96 * (16 * (u.w % 4) + u.l / 4 + 8 * i) + 8 * (u.l % 4) + 32 * m + v) (hp : p = .gl true 8 (Glo.product i m).term)
  | preSquare (s i v : Nat) (hx : x.1.ticks = false) (hw : u.w = 3) (hi : i < 2) (hs : u.b + 148 * s < 20 * u.tiles) (hj : j = 7 + s) (hb : b = .scratch) (hv : v < 4)
      (ho : o = 128000 * u.tiles + 256 * (u.b + 148 * s) + 4 * (u.l + 32 * i) + v) (hp : p = .gl true 4 (Glo.preSquare i).term)
  | new (n v : Nat) (hx : x.1.ticks = false) (hw : 16 ≤ u.w ∧ u.w < 20) (hl : u.l < 24) (hj : j = 7 + (u.iters + 1) * n + u.iters) (hb : b = if u.l < 4 then .newPre else if u.l < 8 then .newPost else .newComb) (hv : v < 4)
      (ho : o = (if u.l < 4 then 16 * u.token n + 4 * u.l else if u.l < 8 then 16 * u.token n + 4 * (u.l - 4) else 64 * u.token n + 4 * (u.l - 8)) + v) (hp : p = .gl true 4 Glo.new.term)
  | copy (s k o0 : Nat) (z : Bool) (hx : x.1.ticks = false) (hw : u.w = 3) (he : u.el = true) (hk : k < 4) (hj : j = 7 + s) (hb : b = if z then .newResidual else .y)
      (ho : if z then (o / 128 % 80 = k + 4 * ((u.b + 148 * s) % 20) ∧ o / 40960 / 64 = (u.b + 148 * s) / 20) else (o / 128 % 80 = k + 4 * ((u.b + 148 * s) % 20) ∧ o / 10240 / 64 = (u.b + 148 * s) / 20)) (hp : p = .save b o0 (.big k z))
  | out (m v : Nat) (two : Bool) (hx : x.1.ticks = true) (hm : m < partLen (u.task x.2.tk % 3)) (hb : b = .y) (hv : v < 16)
      (ho : o = 10240 * (2 * (u.task x.2.tk / 3) + if two then 1 else 0) + 2 * (partAt (u.task x.2.tk % 3) + 256 * m + 8 * u.l) + v) (hp : p = .gl true 16 (Glo.out (partAt (u.task x.2.tk % 3)) m two).term)

theorem HeapUse.what {u : Who} (f : u.Fits) {rows j : Nat} {x : Tag × Spot} (a : u.At j x) {p : Place} {b : Buf} {o : Nat} (h : HeapUse u rows x p true b o) (hc : b ≠ .counters) : Writes u j x p b o := by
  obtain ⟨t, a0⟩ := x
  rcases h with @⟨n, g, v, hg, hp, hv, rfl, ho⟩ | ⟨-, -, -, hw, -, -, -⟩ | ⟨-, -, hw, -, -⟩ | ⟨ht, hp, -, hv, ho⟩
  · rcases heap_stores hg hc with ⟨el, last, q, rfl, rfl, i, hi, rfl⟩ | ⟨w, el, q, last, rfl, rfl, rfl⟩ | ⟨w, el, q, h', last, rfl, rfl, i, hi, m, hm, rfl⟩ | ⟨last, rfl, rfl, rfl⟩ | ⟨p', c, rfl, rfl, m, hm, two, rfl⟩
    · obtain ⟨hw, -, s, hs, hj, -, -, rfl⟩ := a
      exact .preSquare s i v rfl hw hi (split_lt f hs) hj rfl hv ho hp
    · obtain ⟨h1, h2, -, -, hh, s, hs, hj, -, -, rfl⟩ := a
      exact .square s v rfl ⟨h1, h2⟩ (by have := of_decide_eq_false hh.symm; omega) (split_lt f hs) hj rfl hv ho hp
    · obtain ⟨h1, h2, -, -, hh, s, hs, hj, -, -, rfl⟩ := a
      exact .product s i m v rfl ⟨h1, h2⟩ hi hm (split_lt f hs) hj rfl hv (by simpa [Glo.off, laneRow, Who.split] using ho) hp
    · obtain ⟨h1, h2, hh, n, hn, -, hj, rfl⟩ := a
      exact .new n v rfl ⟨h1, h2⟩ (by have := of_decide_eq_false hh.symm; omega) hj rfl hv ho hp
    · obtain ⟨-, n, -, -, hp', -, rfl⟩ := a
      subst hp'
      exact .out m v two rfl hm rfl hv ho hp
  · cases hw
  · cases hw
  · cases ht with
    | newResidual hk =>
      obtain ⟨hw, he, s, hs, hj, -, -, rfl⟩ := a
      exact .copy s _ _ true rfl hw he.symm hk hj rfl (big_at hk true rfl hv ho) hp
    | y hk =>
      obtain ⟨hw, he, s, hs, hj, -, -, rfl⟩ := a
      exact .copy s _ _ false rfl hw he.symm hk hj rfl (big_at hk false rfl hv ho) hp

theorem one_writer {u u' : Who} (f : u.Fits) (f' : u'.Fits) (M : Fellows u u') {rows j j' : Nat} {x x' : Tag × Spot} (a : u.At j x) (a' : u'.At j' x') {p p' : Place} {b : Buf} {o : Nat}
    (h : HeapUse u rows x p true b o) (h' : HeapUse u' rows x' p' true b o) (hc : b ≠ .counters) :
    (u.b = u'.b ∧ u.w = u'.w ∧ u.l = u'.l ∧ j = j' ∧ p.same p' = true) ∨ b = .y ∧ Twice u u' x x' p p' := by
  have hl := f.l
  have hl' := f'.l
  have hub := f.b
  have hub' := f'.b
  have ht : u.tiles = u'.tiles := by unfold Who.tiles; rw [M.rows]
  have hn : ∀ {q : Prop} [Decidable q], (if q then Buf.newPost else Buf.newComb) ≠ .scratch ∧ (if q then Buf.newPost else Buf.newComb) ≠ .y ∧ (if q then Buf.newPost else Buf.newComb) ≠ .newResidual := by intro q _; split <;> simp
  have hn' : ∀ {q q' : Prop} [Decidable q] [Decidable q'], (if q then Buf.newPre else if q' then Buf.newPost else Buf.newComb) ≠ .scratch ∧ (if q then Buf.newPre else if q' then Buf.newPost else Buf.newComb) ≠ .y ∧ (if q then Buf.newPre else if q' then Buf.newPost else Buf.newComb) ≠ .newResidual := by
    intro q q' _ _; split <;> simp [hn]
  have hz : ∀ z : Bool, (if z then Buf.newResidual else .y) ≠ .scratch := by simp
  have W := h.what f a hc
  have W' := h'.what f' a' hc
  clear h h' a a'
  cases W with
  | square s v hx hw h1 hs hj hb hv ho hp =>
    cases W' with
    | square s' v' hx' hw' h1' hs' hj' hb' hv' ho' hp' =>
      have : u.b + 148 * s = u'.b + 148 * s' := by omega
      obtain ⟨h2, rfl⟩ := splits_same f f' this
      exact .inl ⟨h2, by omega, by omega, by omega, by subst hp hp'; simp [Place.same]⟩
    | product s' i' m' v' _ hw' hi' hm' hs' _ _ hv' ho' _ => omega
    | preSquare s' i' v' _ hw' hi' hs' _ _ hv' ho' _ => omega
    | new _ _ _ _ _ _ hb' => exact (hn'.1 (hb'.symm.trans hb)).elim
    | copy _ _ _ z _ _ _ _ _ hb' => exact (hz z (hb'.symm.trans hb)).elim
    | out _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | product s i m v hx hw hi hm hs hj hb hv ho hp =>
    cases W' with
    | square s' v' hx' hw' h1' hs' hj' hb' hv' ho' hp' => omega
    | product s' i' m' v' _ hw' hi' hm' hs' hj' _ hv' ho' hp' =>
      have : u.b + 148 * s = u'.b + 148 * s' := by omega
      obtain ⟨h2, rfl⟩ := splits_same f f' this
      have h3 : 16 * (u.w % 4) + u.l / 4 + 8 * i = 16 * (u'.w % 4) + u'.l / 4 + 8 * i' := by omega
      obtain rfl : i = i' := by omega
      obtain rfl : m = m' := by omega
      exact .inl ⟨h2, by omega, by omega, by omega, by subst hp hp'; simp [Place.same]⟩
    | preSquare s' i' v' _ hw' hi' hs' _ _ hv' ho' _ => omega
    | new _ _ _ _ _ _ hb' => exact (hn'.1 (hb'.symm.trans hb)).elim
    | copy _ _ _ z _ _ _ _ _ hb' => exact (hz z (hb'.symm.trans hb)).elim
    | out _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | preSquare s i v hx hw hi hs hj hb hv ho hp =>
    cases W' with
    | square s' v' hx' hw' h1' hs' hj' hb' hv' ho' hp' => omega
    | product s' i' m' v' _ hw' hi' hm' hs' _ _ hv' ho' _ => omega
    | preSquare s' i' v' _ hw' hi' hs' hj' _ hv' ho' hp' =>
      have : u.b + 148 * s = u'.b + 148 * s' := by omega
      obtain ⟨h2, rfl⟩ := splits_same f f' this
      obtain rfl : i = i' := by omega
      exact .inl ⟨h2, by omega, by omega, by omega, by subst hp hp'; simp [Place.same]⟩
    | new _ _ _ _ _ _ hb' => exact (hn'.1 (hb'.symm.trans hb)).elim
    | copy _ _ _ z _ _ _ _ _ hb' => exact (hz z (hb'.symm.trans hb)).elim
    | out _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | new n v hx hw h1 hj hb hv ho hp =>
    cases W' with
    | square _ _ _ _ _ _ _ hb' => exact (hn'.1 (hb.symm.trans hb')).elim
    | product _ _ _ _ _ _ _ _ _ _ hb' => exact (hn'.1 (hb.symm.trans hb')).elim
    | preSquare _ _ _ _ _ _ _ _ hb' => exact (hn'.1 (hb.symm.trans hb')).elim
    | new n' v' _ hw' h1' hj' hb' hv' ho' hp' =>
      have h2 : u.l = u'.l ∧ u.token n = u'.token n' := by
        rw [hb] at hb'
        split_ifs at hb' ho ho' <;> first | (cases hb'; done) | omega
      have h3 : u.b = u'.b ∧ u.w = u'.w ∧ n = n' := by have := h2.2; simp only [Who.token] at this; omega
      obtain ⟨h4, h5, rfl⟩ := h3
      exact .inl ⟨h4, h5, h2.1, by rw [hj, hj', M.iters], by subst hp hp'; simp [Place.same]⟩
    | copy _ _ _ z _ _ _ _ _ hb' => cases z; exacts [(hn'.2.1 (hb.symm.trans hb')).elim, (hn'.2.2 (hb.symm.trans hb')).elim]
    | out _ _ _ _ _ hb' => exact (hn'.2.1 (hb.symm.trans hb')).elim
  | copy s k o0 z hx hw he hk hj hb ho hp =>
    cases W' with
    | square _ _ _ _ _ _ _ hb' => exact (hz z (hb.symm.trans hb')).elim
    | product _ _ _ _ _ _ _ _ _ _ hb' => exact (hz z (hb.symm.trans hb')).elim
    | preSquare _ _ _ _ _ _ _ _ hb' => exact (hz z (hb.symm.trans hb')).elim
    | new _ _ _ _ _ _ hb' => cases z; exacts [(hn'.2.1 (hb'.symm.trans hb)).elim, (hn'.2.2 (hb'.symm.trans hb)).elim]
    | copy s' k' o0' z' hx' hw' he' hk' hj' hb' ho' hp' =>
      obtain rfl : z = z' := by rw [hb] at hb'; cases z <;> cases z' <;> simp at hb' ⊢
      have h1 : (o / 128 % 80 = k + 4 * ((u.b + 148 * s) % 20) ∧ o / 128 % 80 = k' + 4 * ((u'.b + 148 * s') % 20)) ∧ (u.b + 148 * s) / 20 = (u'.b + 148 * s') / 20 := by
        cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ho ho' <;> exact ⟨⟨ho.1, ho'.1⟩, ho.2.symm.trans ho'.2⟩
      have : u.b + 148 * s = u'.b + 148 * s' := by omega
      obtain ⟨h2, rfl⟩ := splits_same f f' this
      obtain rfl : k = k' := by omega
      exact .inl ⟨h2, by omega, M.el h2 (by omega) he he', by omega, by subst hp hp'; simp [Place.same, Box.same]⟩
    | out m v two hx' _ hb' => exact .inr ⟨hb', .before hx hx'⟩
  | out m v two hx hm hb hv ho hp =>
    cases W' with
    | square _ _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
    | product _ _ _ _ _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
    | preSquare _ _ _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
    | new _ _ _ _ _ _ hb' => exact (hn'.2.1 (hb'.symm.trans hb)).elim
    | copy _ _ _ _ hx' => exact .inr ⟨hb, .after hx hx'⟩
    | out m' v' two' hx' hm' _ hv' ho' hp' =>
      refine .inr ⟨hb, ?_⟩
      have h1 : ∀ r < 3, ∀ m < partLen r, partAt r + 256 * m + 256 ≤ 5120 := by decide
      have h2 : ∀ r < 3, ∀ m < partLen r, ∀ r' < 3, ∀ m' < partLen r', partAt r + 256 * m = partAt r' + 256 * m' → r = r' ∧ m = m' := by
        clear * -
        intro r hr m hm r' hr' m' hm'
        interval_cases r <;> interval_cases r' <;> simp only [partAt, partLen] at hm hm' ⊢ <;> norm_num at hm hm' ⊢ <;> omega
      have h3 := h1 _ (Nat.mod_lt _ (by omega)) _ hm
      have h3' := h1 _ (Nat.mod_lt _ (by omega)) _ hm'
      have hd : ∀ r, 256 ∣ partAt r := by intro r; unfold partAt; split_ifs <;> decide
      obtain ⟨c, hc⟩ := hd (u.task x.2.tk % 3)
      obtain ⟨c', hc'⟩ := hd (u'.task x'.2.tk % 3)
      have h4 : 2 * (u.task x.2.tk / 3) + (if two then 1 else 0) = 2 * (u'.task x'.2.tk / 3) + if two' then 1 else 0 := by omega
      have h5 : partAt (u.task x.2.tk % 3) + 256 * m = partAt (u'.task x'.2.tk % 3) + 256 * m' := by omega
      have h6 : u.l = u'.l := by omega
      obtain ⟨h7, rfl⟩ := h2 _ (Nat.mod_lt _ (by omega)) _ hm _ (Nat.mod_lt _ (by omega)) _ hm' h5
      obtain rfl : two = two' := by cases two <;> cases two' <;> simp at h4 ⊢ <;> omega
      have h8 : u.task x.2.tk / 3 = u'.task x'.2.tk / 3 := by omega
      exact .again hx hx' (by omega) h6 (by rw [hp, hp', h7])

/-- **The words of the counters buffer**, which are 128 bytes apart, that the thread `u` counts in (`wr`) or polls at its leg `j`: Norm's tiles from 0, Mix's from 16384. -/
inductive Counts (u : Who) (j : Nat) (x : Tag × Spot) : Bool → Nat → Prop
  /-- Preparing: the count of the thread's own tile. -/
  | mix (hj : j = 2) (hx : x.1 = .mix true) (h : u.head < u.tiles) : Counts u j x true (16384 + u.head)
  | norm (hj : j = 4) (hx : x.1 = .norm true) (h : u.head < u.tiles) : Counts u j x true u.head
  /-- And of the tiles of its groups. -/
  | mixR (i : Nat) (hj : j = 3) (h : u.head + 113664 * i < u.mixes) : Counts u j x true (16384 + (u.head + 113664 * i) / 16)
  | normR (i : Nat) (hj : j = 5) (h : u.head + 113664 * i < u.norms) : Counts u j x true ((u.head + 113664 * i) / 24)
  /-- Each lane of warp 3 tells Norm of its split, the elected of warp 12 Mix. -/
  | toNorm (s : Nat) (hs : s < u.splits) (hw : u.w = 3) (hj : j = 7 + s) (hx : x.2 = u.split s) : Counts u j x true ((u.b + 148 * s) / 20)
  | toMix (s : Nat) (hs : s < u.splits) (hw : u.w = 12) (he : u.el = true) (hj : j = 7 + s) (hx : x.2 = u.split s) : Counts u j x true (16384 + (u.b + 148 * s) / 20)
  /-- A token of Mix waits, and a ticket of Norm. -/
  | ofMix (n : Nat) (hn : n < u.tokens) (hw : 16 ≤ u.w ∧ u.w < 20) (hj : j = 7 + (u.iters + 1) * n) (hx : x.2 = u.spell n 0) : Counts u j x false (16384 + u.token n / 64)
  | ofNorm (n : Nat) (hw : u.ticks) (hj : j = u.tickAt n) (hf : u.fine (n + 1) = true) (hx : x.2.tk = u.tk n) : Counts u j x false (u.task (u.tk n) / 3 / 32)

theorem HeapUse.counts {u : Who} {rows j : Nat} {x : Tag × Spot} (a : u.At j x) {p : Place} {wr : Bool} {o : Nat} (h : HeapUse u rows x p wr .counters o) :
    ∃ m v, Counts u j x wr m ∧ v < 4 ∧ o = 128 * m + v ∧ ∃ c, p = .gl wr 4 (Glo.count c).term := by
  obtain ⟨t, a0⟩ := x
  rcases h with @⟨n, g, v, hg, hp, hv, hb, ho⟩ | ⟨-, -, -, -, hb, -, -⟩ | ⟨ht, -, -, -, -⟩ | ⟨ht, -, -, -, -⟩
  · obtain ⟨c, rfl⟩ : ∃ c, g = .count c := by
      cases g <;> simp only [Glo.buf, reduceCtorEq] at hb
      · exact ⟨_, rfl⟩
      · split_ifs at hb
    have key : n = 4 ∧ Counts u j (t, a0) wr (c.word u a0) := by
      cases t <;> simp only [Tag.heap, List.not_mem_nil] at hg
      case mix on => cases on <;> simp at hg; obtain ⟨rfl, rfl, rfl⟩ := hg; exact ⟨rfl, .mix a.1 rfl (of_decide_eq_true a.2.1.symm)⟩
      case norm on => cases on <;> simp at hg; obtain ⟨rfl, rfl, rfl⟩ := hg; exact ⟨rfl, .norm a.1 rfl (of_decide_eq_true a.2.1.symm)⟩
      case mixR c' =>
        obtain ⟨hj, rfl, -⟩ := a
        simp at hg; obtain ⟨i, hi, rfl, rfl, rfl⟩ := hg
        exact ⟨rfl, .mixR i hj (by unfold Who.shares at hi; omega)⟩
      case normR c' =>
        obtain ⟨hj, rfl, -⟩ := a
        simp at hg; obtain ⟨i, hi, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hg <;>
        exact ⟨rfl, .normR i hj (by unfold Who.shares at hi; omega)⟩
      case coef el last q =>
        obtain ⟨hw, -, s, hs, hj, -, -, rfl⟩ := a
        simp at hg; obtain ⟨rfl, rfl, rfl⟩ := hg
        exact ⟨rfl, .toNorm s hs hw hj rfl⟩
      case drain w el q h' last =>
        obtain ⟨-, -, h1, h2, -, s, hs, hj, -, -, rfl⟩ := a
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · split at hg <;> simp at hg
        · split at hg <;> simp at hg
          next h0 =>
          obtain ⟨rfl, rfl, rfl⟩ := hg
          simp only [Bool.and_eq_true] at h0
          exact ⟨rfl, .toMix s hs (of_decide_eq_true (h1.symm.trans h0.1)) (h2.symm.trans h0.2) hj rfl⟩
        · simp at hg
      case tok c' one =>
        obtain ⟨h1, h2, -, -, n', hn, hj, rfl⟩ := a
        simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hg
        rcases hg with ((hg | hg) | hg) | hg
        · obtain ⟨rfl, rfl, hg⟩ := hg; cases hg; exact ⟨rfl, .ofMix n' hn ⟨h1, h2⟩ hj rfl⟩
        · split at hg <;> simp at hg
        · split at hg <;> simp at hg
        · simp at hg
      case tokE h' last => cases h' <;> simp at hg
      case tick p' c' =>
        obtain ⟨h1, n', hj, hf, -, -, rfl⟩ := a
        simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hg
        rcases hg with (hg | hg) | hg
        · obtain ⟨rfl, rfl, hg⟩ := hg; cases hg; exact ⟨rfl, .ofNorm n' h1 hj hf rfl⟩
        · split at hg <;> simp at hg
        · obtain ⟨m, -, hg⟩ := List.mem_flatMap.1 hg
          rcases List.mem_append.1 hg with hg | hg
          · obtain ⟨e, -, hg⟩ := List.mem_flatMap.1 hg; simp at hg
          · rcases List.mem_cons.1 hg with hg | hg
            · simp at hg
            · split at hg <;> simp at hg
    obtain ⟨rfl, k⟩ := key
    exact ⟨_, v, k, hv, ho, c, hp⟩
  · cases hb
  · dsimp only at ht; cases ht <;> simp_all
  · dsimp only at ht; cases ht

section
variable {S : Launches} {X : Run S} (W : Ways X)

theorem Ways.mates {κ : Fin S.launches.length} {u u' : Threads S} (h : u.1 = κ) (h' : u'.1 = κ) : Fellows (W.who u) (W.who u') := by
  obtain ⟨κ1, t⟩ := u
  obtain ⟨κ2, t'⟩ := u'
  dsimp only at h h'
  subst h h'
  refine ⟨?_, ?_, fun hb hw he he' => ?_⟩
  · rw [(W.words _).rows, (W.words _).rows]
  · unfold Who.iters; rw [W.isPrm _ 214, W.isPrm _ 214]
  rw [W.isEl] at he he'
  rw [W.isB, W.isB] at hb
  rw [W.isW, W.isW] at hw
  rw [W.isL, W.isL]
  have h1 := of_decide_eq_true he
  have h2 := of_decide_eq_true he'
  dsimp only at *
  rw [← h1, ← h2, hw, Fin.ext hb]

/-- **Two writes of a byte of a buffer** of launch `κ`, not the counters, are of one step of one thread; in `y` they may also be a ticket's and a split's, or those of one lane and line for two tickets of one task. -/
theorem Ways.writers {e e' : X.E} (hi : ¬X.H.IsInit e) (hi' : ¬X.H.IsInit e') (hm : X.H.IsMemOp e) (hm' : X.H.IsMemOp e') (hw : X.H.Writes e) (hw' : X.H.Writes e') {κ : Fin S.launches.length} {b : Buf} {o : Nat}
    (hc : b ≠ .counters) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) (hl' : X.H.In e' (hp ⟨S, κ⟩ b o)) :
    (∃ u n, u.1 = κ ∧ X.From e u n ∧ X.From e' u n) ∨
    b = .y ∧ ∃ u u' j j' x x' it it' p p', u.1 = κ ∧ u'.1 = κ ∧ W.Use e u j x it p true ∧ W.Use e' u' j' x' it' p' true ∧ HeapUse (W.who u) (Job.rows ⟨S, u.1⟩) x p true b o ∧ HeapUse (W.who u') (Job.rows ⟨S, u'.1⟩) x' p' true b o ∧
      Twice (W.who u) (W.who u') x x' p p' := by
  obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap hi hm hl
  obtain ⟨u', j', x', it', p', wr', h1', U', H'⟩ := W.heap hi' hm' hl'
  obtain rfl := U.writes.2 hw
  obtain rfl := U'.writes.2 hw'
  have h1 := h1.resolve_left hc
  have h1' := h1'.resolve_left hc
  have hr : Job.rows ⟨S, u.1⟩ = Job.rows ⟨S, u'.1⟩ := by rw [h1, h1']
  rcases one_writer (W.fits u) (W.fits u') (W.mates h1 h1') U.who U'.who H (hr ▸ H') hc with ⟨h2, h3, h4, h5, h6⟩ | ⟨h2, h3⟩
  · refine .inl ⟨u, _, h1, U.step, ?_⟩
    obtain rfl : u = u' := by
      rw [W.isB, W.isB] at h2
      rw [W.isW, W.isW] at h3
      rw [W.isL, W.isL] at h4
      obtain ⟨κ1, b1, t1⟩ := u
      obtain ⟨κ2, b2, t2⟩ := u'
      dsimp only at *
      subst h1 h1'
      obtain rfl := Fin.ext h2
      obtain rfl : t1 = t2 := Fin.ext (by omega)
      rfl
    obtain rfl : j = j' := by omega
    obtain rfl := Option.some.inj (U.tag.symm.trans U'.tag)
    have h7 := List.all_eq_true.1 once_ok _ (Tag.mem_all _ (Who.okay (W.fits _) U.tag))
    have st : ∀ {it : Item} {p p' : Place}, it.place = some p → (p.same p' = true ∨ p'.same p = true) → it.stores = true := by
      intro it p p' h h'
      unfold Item.stores; rw [h]
      unfold Place.same at h'
      cases p <;> cases p' <;> first | rfl | (simp at h'; done) | skip
      rename_i a _ _ b _ _
      cases a <;> cases b <;> first | rfl | (simp at h'; done)
    have h8 := List.all_eq_true.1 (List.all_eq_true.1 h7 it (List.mem_filter.2 ⟨U.item, st U.place (.inl h6)⟩)) it' (List.mem_filter.2 ⟨U'.item, st U'.place (.inr h6)⟩)
    simp only [U.place, U'.place, h6, Bool.not_true, Bool.false_or] at h8
    rw [Nat.eq_of_beq_eq_true h8]
    exact U'.step
  · exact .inr ⟨h2, u, u', j, j', x, x', it, it', p, p', h1, h1', U, U', H, H', h3⟩

/-- **Who touches byte `o` of the counters**: a thread of any launch, by an atom or a poll of a word that `Counts` names. -/
theorem Ways.count {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {o : Nat} (hl : X.H.In e (hp ⟨S, κ⟩ .counters o)) :
    ∃ (u : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool) (m v : Nat), W.Use e u j x it p wr ∧ Counts (W.who u) (j + (W.who u).skip) x wr m ∧ v < 4 ∧ o = 128 * m + v ∧ ∃ c, p = .gl wr 4 (Glo.count c).term := by
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap hi hm hl
  obtain ⟨m, v, h⟩ := H.counts U.who
  exact ⟨u, j, x, it, p, wr, m, v, U, h⟩

include W in
/-- **Nothing writes what a launch only reads.** -/
theorem Ways.unwritten {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {κ : Fin S.launches.length} {b : Buf} {o : Nat} (hl : X.H.In e (hp ⟨S, κ⟩ b o))
    (hb : b = .residual ∨ b = .x ∨ b = .fn ∨ b = .pre ∨ b = .post ∨ b = .comb ∨ b = .scales ∨ b = .bases ∨ b = .weight) : ¬X.H.Writes e := by
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap hi hm hl
  intro h
  obtain rfl := U.writes.2 h
  have := H.written
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
end

end Lachesis.MegaMhc
