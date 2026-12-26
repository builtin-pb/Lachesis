import Kernels.GemmListener.Told
import Kernels.GemmListener.Order

/-! # A path, record by record

`Path` says of a run how it goes along a list; here is what that says of its `i`-th record: which entry's it is (`tagAt`), what the thread had been told before it (`toldAt`), and that all entries before it have been done, or passed over by a lane that is not elected (`Upto`).
-/

namespace Lachesis.GemmListener
open Front Flow

abbrev Tag := Option (Entry × Nat × St × St)

def tagAt (ts : List Tag) (i : Nat) : Option Entry := (ts[i]?).join.map (·.1)
/-- What a thread, told `q` at first, has been told before record `i`. -/
def toldAt (q : St) (ts : List Tag) : Nat → St
  | 0 => q
  | i + 1 => match ts[i]? with | some (some (_, _, _, q1)) => q1 | _ => toldAt q ts i

theorem toldAt_stay {q : St} {ts : List Tag} {i : Nat} (h : tagAt ts i = none) : toldAt q ts (i + 1) = toldAt q ts i := by
  unfold tagAt at h
  rcases e : ts[i]? with _ | _ | ⟨_, _, _, _⟩
  · simp [toldAt, e]
  · simp [toldAt, e]
  · rw [e] at h; cases h

theorem toldAt_cons (q : St) (c : Tag) (ts : List Tag) : ∀ i, toldAt q (c :: ts) (i + 1) = toldAt (match c with | some (_, _, _, q1) => q1 | none => q) ts i
  | 0 => by rcases c with _ | ⟨_, _, _, _⟩ <;> rfl
  | i + 1 => by
    have ih := toldAt_cons q c ts i
    rcases e : ts[i]? with _ | _ | ⟨_, _, _, _⟩ <;> rw [toldAt] <;> simp only [List.getElem?_cons_succ, e, toldAt] <;> exact ih

/-- Entry `y` was done before record `i`, or passed over: only the elected lane does it. -/
def Passed (q : St) (ts : List Tag) (i : Nat) (y : Entry) : Prop := (∃ i' < i, tagAt ts i' = some y) ∨ ∃ i' ≤ i, y.lead = true ∧ (toldAt q ts i').fl = false
/-- Before record `i` stands all of the list `F` but `F2`. -/
def Upto (F : List Entry) (q : St) (ts : List Tag) (i : Nat) (F2 : List Entry) : Prop := ∃ F1, F = F1 ++ F2 ∧ ∀ y ∈ F1, Passed q ts i y

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat}

/-- Record `r` is entry `x`'s: made as it says, or, for a senseless square, not at all. -/
inductive Made (k : KLaunch) (d : KDecoded) (t : Thread k) (a : Nat → Nat) (q : St) (x : Entry) (r : Rec) (q1 : St) : Prop
  | did {m m'} (hm : x.m = m + q.slip) (h : Did k d t.1 (wp t) (ln t) x.i m x.act q r m' q1) (ho : x.v = 0 → x.act.isMeet = true → Heeds r (Right (wp t) x.i x.act) ∨ r.fails = true ∧ ∃ i n, x.act = .barSync i n)
      (ha : ∀ s v, x.act = .answer s v → ∀ fp y, r = ⟨[[.acc ⟨fp, .read .weak .ret (.num y)⟩]], []⟩ → y % 2 ^ 128 = a v)
  | stray (hv : 0 < x.v ∧ ¬Real k a (x.v - 1)) (h : Astray r) (hx : ((∃ n, x.act = .row n) ∨ (∃ n, x.act = .colOne n) ∨ ∃ j X Y Z, x.act = .store j X Y Z) ∧ q1 = { q with row := q1.row, scale := q1.scale, col := q1.col })

variable {m m' : Nat} {q q' : St} {F F' : List Entry} {rs : List Rec} {ts : List Tag} {i i' : Nat} {x x' : Entry} {r : Rec}

/-- What a path says of its `i`-th record. -/
def At1 (k : KLaunch) (d : KDecoded) (t : Thread k) (a : Nat → Nat) (q : St) (F : List Entry) (ts : List Tag) (i : Nat) (r : Rec) : Prop :=
  (tagAt ts i = none ∧ (Quiet k d r ∧ Heard k d r ∨ ∃ x F2, Upto F q ts i (x :: F2) ∧ (x.act.glob = true ∧ 0 < x.v ∧ ¬Real k a (x.v - 1)) ∧ Astray r)) ∨
    ∃ x F2, tagAt ts i = some x ∧ Upto F q ts i (x :: F2) ∧ (x.lead = true → (toldAt q ts i).fl = true) ∧ Made k d t a (toldAt q ts i) x r (toldAt q ts (i + 1))

theorem Upto.nil : Upto F q ts i F := ⟨[], rfl, nofun⟩
theorem Upto.skip {F2 : List Entry} (hl : x.lead = true) (hf : q.fl = false) (h : Upto F q ts i F2) : Upto (x :: F) q ts i F2 := by
  obtain ⟨F1, rfl, h⟩ := h
  refine ⟨x :: F1, rfl, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact .inr ⟨0, Nat.zero_le _, hl, hf⟩
  · exact h y hy
theorem Passed.shift {c : Tag} {y : Entry} {q1 : St} (hq : (match (motive := Tag → St) c with | some (_, _, _, q1) => q1 | none => q) = q1) (h : Passed q1 ts i y) : Passed q (c :: ts) (i + 1) y := by
  rcases h with ⟨i', hi, h⟩ | ⟨i', hi, hl, h⟩
  · exact .inl ⟨i' + 1, by omega, by simpa [tagAt] using h⟩
  · exact .inr ⟨i' + 1, by omega, hl, by rw [toldAt_cons, hq]; exact h⟩
theorem Upto.stay {F2 : List Entry} (h : Upto F q ts i F2) : Upto F q (none :: ts) (i + 1) F2 := h.imp fun _ h => ⟨h.1, fun y hy => (h.2 y hy).shift rfl⟩
theorem Upto.did {F2 : List Entry} {q1 : St} {mm : Nat × St} (h : Upto F q1 ts i F2) : Upto (x :: F) q (some (x, mm.1, mm.2, q1) :: ts) (i + 1) F2 := by
  obtain ⟨F1, rfl, h⟩ := h
  refine ⟨x :: F1, rfl, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact .inl ⟨0, Nat.succ_pos _, rfl⟩
  · exact (h y hy).shift rfl

theorem At1.stay (h : At1 k d t a q F ts i r) : At1 k d t a q F (none :: ts) (i + 1) r := by
  rcases h with ⟨h1, h2⟩ | ⟨x, F2, h1, h2, h3, h4⟩
  · exact .inl ⟨by simpa [tagAt] using h1, h2.imp_right fun ⟨x, F2, h, h'⟩ => ⟨x, F2, h.stay, h'⟩⟩
  · exact .inr ⟨x, F2, by simpa [tagAt] using h1, h2.stay, by rw [toldAt_cons]; exact h3, by rw [toldAt_cons, toldAt_cons]; exact h4⟩
theorem At1.did {q1 : St} {mm : Nat × St} (h : At1 k d t a q1 F ts i r) : At1 k d t a q (x :: F) (some (x, mm.1, mm.2, q1) :: ts) (i + 1) r := by
  rcases h with ⟨h1, h2⟩ | ⟨x, F2, h1, h2, h3, h4⟩
  · exact .inl ⟨by simpa [tagAt] using h1, h2.imp_right fun ⟨x, F2, h, h'⟩ => ⟨x, F2, h.did, h'⟩⟩
  · exact .inr ⟨x, F2, by simpa [tagAt] using h1, h2.did, by rw [toldAt_cons]; exact h3, by rw [toldAt_cons, toldAt_cons]; exact h4⟩
theorem At1.skip (hl : x.lead = true) (hf : q.fl = false) (h : At1 k d t a q F ts i r) : At1 k d t a q (x :: F) ts i r := by
  rcases h with ⟨h1, h2⟩ | ⟨y, F2, h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2.imp_right fun ⟨y, F2, h, h'⟩ => ⟨y, F2, h.skip hl hf, h'⟩⟩
  · exact .inr ⟨y, F2, h1, h2.skip hl hf, h3, h4⟩

/-- **A path, record by record**, and where it ends: behind all of the list but `F'`, unless a meeting at a barrier of the block failed. -/
theorem Path.facts (p : Path k d t a m q F rs ts m' q' F') : ts.length = rs.length ∧ toldAt q ts rs.length = q' ∧ (∀ {i : Nat} {r : Rec}, rs[i]? = some r → At1 k d t a q F ts i r) ∧
    (Upto F q ts rs.length F' ∨ F' = [] ∧ ∃ r ∈ rs, r.fails = true) := by
  induction p with
  | nil => exact ⟨rfl, rfl, by simp, .inl .nil⟩
  | skip hl hf p ih => exact ⟨ih.1, ih.2.1, fun h => (ih.2.2.1 h).skip hl hf, ih.2.2.2.imp_left (.skip hl hf)⟩
  | @step m q F r tg m1 q1 F1 rs ts m' q' F' h p ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    have over (h : F1 = [] ∧ r.fails = true) : F' = [] := by
      obtain ⟨rfl, -⟩ := h
      exact ih4.elim (fun ⟨F1, e, _⟩ => (List.append_eq_nil_iff.1 e.symm).2) And.left
    refine ⟨congrArg (· + 1) ih1, ?_, fun {i r'} hr => ?_, ?_⟩
    · rw [List.length_cons, toldAt_cons, ← ih2]
      cases h <;> rfl
    · cases i with
      | zero =>
        cases hr
        cases h with
        | quiet h o => exact .inl ⟨rfl, .inl ⟨h, o⟩⟩
        | dull hg hv h => exact .inl ⟨rfl, .inr ⟨_, _, .nil, ⟨hg, hv⟩, h⟩⟩
        | blind hv h hl hx => exact .inr ⟨_, _, rfl, .nil, hl, .stray hv h (by rcases hx with ⟨⟨_, h⟩, e⟩ | ⟨⟨_, h⟩, e⟩ <;> (refine ⟨by simp [h], ?_⟩; show q1 = { q with row := q1.row, scale := q1.scale, col := q1.col }; rw [e]))⟩
        | did hm hl h ho ha hb => exact .inr ⟨_, _, rfl, .nil, hl, .did hm h (fun h1 h2 => .inl (ho h1 h2)) ha⟩
        | over hm hl h hx hf => exact .inr ⟨_, _, rfl, .nil, hl, .did hm h (fun _ _ => .inr ⟨hf, _, _, hx⟩) fun _ _ e => by rw [hx] at e; cases e⟩
        | lost hv hx hl => exact .inr ⟨_, _, rfl, .nil, hl, .stray hv (.inl rfl) ⟨.inr (.inr ⟨_, _, _, _, hx⟩), rfl⟩⟩
      | succ i =>
        have := ih3 (i := i) hr
        cases h with
        | quiet | dull => exact this.stay
        | blind | did | lost => exact this.did (mm := (_, _))
        | over =>
          have no {x : Entry} {F2 : List Entry} : ¬Upto [] q1 ts i (x :: F2) := fun ⟨_, e, _⟩ => by simp at e
          rcases this with ⟨h1, h2⟩ | ⟨x, F2, -, h2, -⟩
          · exact .inl ⟨by simpa [tagAt] using h1, .inl (h2.resolve_right fun ⟨_, _, h, _⟩ => no h)⟩
          · exact (no h2).elim
    · rw [List.length_cons]
      cases h with
      | quiet | dull => exact ih4.imp .stay (.imp_right fun ⟨r, h, h'⟩ => ⟨r, .tail _ h, h'⟩)
      | blind | did | lost => exact ih4.imp (.did (mm := (_, _))) (.imp_right fun ⟨r, h, h'⟩ => ⟨r, .tail _ h, h'⟩)
      | over _ _ _ _ hf => exact .inr ⟨over ⟨rfl, hf⟩, r, .head _, hf⟩

/-- What is tagged is on the list. -/
theorem Path.tag_mem (p : Path k d t a m q F rs ts m' q' F') (h : tagAt ts i = some x) : x ∈ F := by
  obtain ⟨h1, -, h2, -⟩ := p.facts
  have hi : i < rs.length := by
    by_contra hn
    rw [tagAt, List.getElem?_eq_none (by omega)] at h; cases h
  rcases h2 (List.getElem?_eq_getElem hi) with ⟨h3, -⟩ | ⟨y, F2, h3, ⟨F1, rfl, -⟩, -⟩
  · rw [h] at h3; cases h3
  · rw [h] at h3; cases h3; simp

/-- Records stand as the list has them. -/
theorem Path.tag_lt (p : Path k d t a m q F rs ts m' q' F') (hF : F.Pairwise Entry.lt) : ∀ {i i' : Nat} {x x' : Entry}, tagAt ts i = some x → tagAt ts i' = some x' → i < i' → x.lt x' := by
  induction p with
  | nil => intro i i' x x' h; simp [tagAt] at h
  | skip _ _ _ ih => exact ih (List.pairwise_cons.1 hF).2
  | @step m q F r tg m1 q1 F1 rs ts m' q' F' h p ih =>
    intro i i' x x' h1 h2 hlt
    obtain ⟨i', rfl⟩ : ∃ n, i' = n + 1 := ⟨i' - 1, by omega⟩
    have h2 : tagAt ts i' = some x' := by simpa [tagAt] using h2
    have hm := p.tag_mem h2
    cases i with
    | succ i =>
      refine ih ?_ (by simpa [tagAt] using h1) h2 (by omega)
      cases h <;> first | exact hF | exact (List.pairwise_cons.1 hF).2 | exact .nil
    | zero =>
      cases h with
      | quiet | dull => cases h1
      | over => cases hm
      | blind | did | lost => cases h1; exact (List.pairwise_cons.1 hF).1 _ hm

theorem Step.sub {m1 : Nat} {q1 : St} {F1 : List Entry} {tg : Option Entry} (h : Step k d t a m q F r tg m1 q1 F1) : ∀ y ∈ F1, y ∈ F := by
  cases h <;> intro y hy <;> first | exact hy | exact .tail _ hy | cases hy
theorem Path.sub (p : Path k d t a m q F rs ts m' q' F') : ∀ y ∈ F', y ∈ F := by
  induction p with
  | nil => exact fun _ h => h
  | skip _ _ _ ih => exact fun y h => .tail _ (ih y h)
  | step h _ ih => exact fun y hy => h.sub y (ih y hy)
theorem Path.tag_end (p : Path k d t a m q F rs ts m' q' F') (hF : F.Pairwise Entry.lt) : ∀ {i : Nat} {x y : Entry}, tagAt ts i = some x → y ∈ F' → x.lt y := by
  induction p with
  | nil => intro i x y h; simp [tagAt] at h
  | skip _ _ _ ih => exact ih (List.pairwise_cons.1 hF).2
  | @step m q F r tg m1 q1 F1 rs ts m' q' F' h p ih =>
    intro i x y h1 hy
    cases i with
    | succ i =>
      refine ih ?_ (by simpa [tagAt] using h1) hy
      cases h <;> first | exact hF | exact (List.pairwise_cons.1 hF).2 | exact .nil
    | zero =>
      have hy := p.sub y hy
      cases h with
      | quiet | dull => cases h1
      | over => cases hy
      | blind | did | lost => cases h1; exact (List.pairwise_cons.1 hF).1 _ hy

theorem Path.end_lt (p : Path k d t a m q F rs ts m' q' F') (hF : F.Pairwise Entry.lt) {F2 : List Entry} {y : Entry} (h : F' = x :: F2) (hy : y ∈ F2) : x.lt y := by
  have : F'.Pairwise Entry.lt := by
    clear h
    induction p with
    | nil => exact hF
    | skip _ _ _ ih => exact ih (List.pairwise_cons.1 hF).2
    | step h _ ih => refine ih ?_; cases h <;> first | exact hF | exact (List.pairwise_cons.1 hF).2 | exact .nil
  rw [h] at this; exact (List.pairwise_cons.1 this).1 y hy
/-- An entry of the list was done; or passed over, at its place between the records; or is still to come; or a meeting failed. -/
theorem Path.placed (p : Path k d t a m q F rs ts m' q' F') (hF : F.Pairwise Entry.lt) : ∀ {y : Entry}, y ∈ F → (∃ i, tagAt ts i = some y) ∨
    (∃ i ≤ rs.length, y.lead = true ∧ (toldAt q ts i).fl = false ∧ ∀ {i1 : Nat} {z : Entry}, tagAt ts i1 = some z → (i1 < i ↔ z.lt y)) ∨ y ∈ F' ∨ F' = [] ∧ ∃ i z r, tagAt ts i = some z ∧ rs[i]? = some r ∧ r.fails = true ∧ z.lt y ∧ ∀ i', i < i' → tagAt ts i' = none := by
  have asymm {x y : Entry} (h : x.lt y) (h' : y.lt x) : False := by unfold Entry.lt at h h'; omega
  induction p with
  | nil => exact fun {_} hy => .inr (.inr (.inl hy))
  | skip hl hf p ih =>
    intro y hy
    have hF := List.pairwise_cons.1 hF
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr (.inl ⟨0, Nat.zero_le _, hl, hf, fun h => ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h' => (asymm h' (hF.1 _ (p.tag_mem h))).elim⟩⟩)
    · exact ih hF.2 hy
  | @step m q F r tg m1 q1 F1 rs ts m' q' F' h p ih =>
    intro y hy
    have up {y : Entry} {c : Tag} (hq : (match (motive := Tag → St) c with | some (_, _, _, q1) => q1 | none => q) = q1) (hx : ∀ z, c.map (·.1) = some z → z.lt y)
        (h : (∃ i, tagAt ts i = some y) ∨ (∃ i ≤ rs.length, y.lead = true ∧ (toldAt q1 ts i).fl = false ∧ ∀ {i1 : Nat} {z : Entry}, tagAt ts i1 = some z → (i1 < i ↔ z.lt y)) ∨ y ∈ F' ∨ F' = [] ∧ ∃ i z r, tagAt ts i = some z ∧ rs[i]? = some r ∧ r.fails = true ∧ z.lt y ∧ ∀ i', i < i' → tagAt ts i' = none) :
        (∃ i, tagAt (c :: ts) i = some y) ∨ (∃ i ≤ (r :: rs).length, y.lead = true ∧ (toldAt q (c :: ts) i).fl = false ∧ ∀ {i1 : Nat} {z : Entry}, tagAt (c :: ts) i1 = some z → (i1 < i ↔ z.lt y)) ∨ y ∈ F' ∨ F' = [] ∧ ∃ i z r', tagAt (c :: ts) i = some z ∧ (r :: rs)[i]? = some r' ∧ r'.fails = true ∧ z.lt y ∧ ∀ i', i < i' → tagAt (c :: ts) i' = none := by
      rcases h with ⟨i, h⟩ | ⟨i, h1, h2, h3, h4⟩ | h | ⟨h, i, z, r', h1, h2, h3, h4, h5⟩
      · exact .inl ⟨i + 1, by simpa [tagAt] using h⟩
      · refine .inr (.inl ⟨i + 1, by simpa using h1, h2, by rw [toldAt_cons, hq]; exact h3, fun {i1 z} h => ?_⟩)
        cases i1 with
        | zero => exact ⟨fun _ => hx z (by simpa [tagAt] using h), fun _ => Nat.succ_pos _⟩
        | succ i1 => rw [Nat.succ_lt_succ_iff]; exact h4 (by simpa [tagAt] using h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ⟨h, i + 1, z, r', by simpa [tagAt] using h1, by simpa using h2, h3, h4, fun i' hi => ?_⟩))
        obtain ⟨i', rfl⟩ : ∃ n, i' = n + 1 := ⟨i' - 1, by omega⟩
        simpa [tagAt] using h5 i' (by omega)
    cases h with
    | quiet | dull => exact up rfl nofun (ih hF hy)
    | over _ _ _ _ hf =>
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl ⟨0, rfl⟩
      refine .inr (.inr (.inr ⟨List.eq_nil_iff_forall_not_mem.2 fun y hy => List.not_mem_nil (p.sub y hy), 0, _, r, rfl, rfl, hf, (List.pairwise_cons.1 hF).1 _ hy, fun i' hi => ?_⟩))
      obtain ⟨i', rfl⟩ : ∃ n, i' = n + 1 := ⟨i' - 1, by omega⟩
      cases e : tagAt ts i' with
      | none => simpa [tagAt] using e
      | some z => exact (List.not_mem_nil (p.tag_mem e)).elim
    | blind | did | lost =>
      have hF := List.pairwise_cons.1 hF
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl ⟨0, rfl⟩
      · exact up rfl (fun z hz => by cases hz; exact hF.1 _ hy) (ih hF.2 hy)

/-! ## The loads of answers are the list's -/

theorem Step.answers {m1 : Nat} {q1 : St} {F1 : List Entry} {tg : Option Entry} (h : Step k d t a m q F r tg m1 q1 F1) (hs : ∀ x ∈ F, ∀ s v, x.act = .answer s v → s < 2) {n l : Nat} (hF : F.filterMap ansOf = List.range' n l) :
    (∃ l1, F1.filterMap ansOf = List.range' (if tg.bind ansOf = none then n else n + 1) l1) ∧ (tg.bind ansOf = none ∧ ¬IsAns t.1 r ∨ tg.bind ansOf = some n ∧ IsAns t.1 r) := by
  have other {x : Entry} {F : List Entry} (hF : (x :: F).filterMap ansOf = List.range' n l) (hx : ansOf x = none) : ∃ l1, F.filterMap ansOf = List.range' (if ansOf x = none then n else n + 1) l1 := ⟨l, by rw [ite_eq_left hx]; simpa [List.filterMap_cons, hx] using hF⟩
  cases h with
  | quiet h => exact ⟨⟨l, by simpa using hF⟩, .inl ⟨rfl, h.not_ans⟩⟩
  | dull _ _ h => exact ⟨⟨l, by simpa using hF⟩, .inl ⟨rfl, h.not_ans⟩⟩
  | @blind x _ _ _ _ h _ hx =>
    have e : ansOf x = none := by rcases hx with ⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩ <;> simp [ansOf, h]
    exact ⟨other hF e, .inl ⟨e, h.not_ans⟩⟩
  | @lost x _ _ _ _ _ _ hx =>
    have e : ansOf x = none := by simp [ansOf, hx]
    exact ⟨other hF e, .inl ⟨e, Astray.not_ans (.inl rfl)⟩⟩
  | @over x _ _ _ _ _ _ _ _ h hx =>
    have e : ansOf x = none := by simp [ansOf, hx]
    refine ⟨⟨0, rfl⟩, .inl ⟨e, ?_⟩⟩
    rw [h.ans (fun s v e => by rw [hx] at e; cases e), hx]; simp
  | @did x _ _ _ _ _ _ h =>
    have hr := h.ans (hs x (.head _))
    cases e : ansOf x with
    | none => exact ⟨by simpa [e] using other hF e, .inl ⟨e, by rw [hr]; rintro ⟨s, v, h⟩; simp [ansOf, h] at e⟩⟩
    | some v =>
      have ha : IsAns t.1 r := hr.2 (by unfold ansOf at e; split at e <;> cases e; exact ⟨_, _, ‹_›⟩)
      rw [List.filterMap_cons, e] at hF
      cases l with
      | zero => cases hF
      | succ l => rw [List.range'_succ, List.cons.injEq] at hF; obtain ⟨rfl, hF⟩ := hF; exact ⟨⟨l, by simpa [e] using hF⟩, .inr ⟨e, ha⟩⟩

/-- **Before the entry of the `v`-th answer stand `v` loads of answers.** -/
theorem Path.answers (p : Path k d t a m q F rs ts m' q' F') : ∀ {n l j0 : Nat} {post : List Rec}, F.filterMap ansOf = List.range' n l → (∀ x ∈ F, ∀ s v, x.act = .answer s v → s < 2) → (∀ x ∈ F, x.lead = true → ansOf x = none) →
    (∀ {i : Nat} {x : Entry} {v : Nat}, tagAt ts i = some x → ansOf x = some v → n ≤ v ∧ (GemmListener.loads t.1 j0 (rs ++ post))[v - n]? = some (j0 + i)) ∧
      ∀ {x : Entry} {v : Nat} {F2 : List Entry} {r : Rec} {p' : List Rec}, F' = x :: F2 → ansOf x = some v → post = r :: p' → IsAns t.1 r → n ≤ v ∧ (GemmListener.loads t.1 j0 (rs ++ post))[v - n]? = some (j0 + rs.length) := by
  induction p with
  | nil =>
    intro n l j0 post hF _ _
    refine ⟨fun h => by simp [tagAt] at h, ?_⟩
    rintro x v F2 r p' rfl hx rfl ha
    rw [List.filterMap_cons, hx] at hF
    cases l with
    | zero => cases hF
    | succ l => rw [List.range'_succ, List.cons.injEq] at hF; obtain ⟨rfl, -⟩ := hF; exact ⟨Nat.le_refl _, by simp [GemmListener.loads, ha]⟩
  | skip hl _ _ ih =>
    intro n l j0 post hF hs hn
    exact ih (by simpa [List.filterMap_cons, hn _ (.head _) hl] using hF) (fun x hx => hs x (.tail _ hx)) fun x hx => hn x (.tail _ hx)
  | @step m q F r tg m1 q1 F1 rs ts m' q' F' h p ih =>
    intro n l j0 post hF hs hn
    have sub := h.sub
    obtain ⟨⟨l1, h1⟩, h2⟩ := h.answers hs hF
    obtain ⟨ih1, ih2⟩ := ih (j0 := j0 + 1) (post := post) h1 (fun x hx => hs x (sub x hx)) fun x hx => hn x (sub x hx)
    rcases h2 with ⟨e, ha⟩ | ⟨e, ha⟩
    · simp only [e, ↓reduceIte] at ih1 ih2
      simp only [List.cons_append, GemmListener.loads, ha, ↓reduceIte, List.length_cons]
      refine ⟨fun {i x v} hi hx => ?_, fun h3 h4 h5 h6 => ?_⟩
      · cases i with
        | zero => have : tg = some x := by simpa [tagAt] using hi
                  rw [this, Option.bind_some, hx] at e; cases e
        | succ i => have := ih1 (i := i) (by simpa [tagAt] using hi) hx; exact ⟨this.1, by rw [this.2]; congr 1; omega⟩
      · have := ih2 h3 h4 h5 h6; exact ⟨this.1, by rw [this.2]; congr 1; omega⟩
    · simp only [e, reduceCtorEq, ↓reduceIte] at ih1 ih2
      simp only [List.cons_append, GemmListener.loads, ha, ↓reduceIte, List.length_cons]
      have up {v x : Nat} {L : List Nat} (h : n + 1 ≤ v ∧ L[v - (n + 1)]? = some x) : n ≤ v ∧ (j0 :: L)[v - n]? = some x := ⟨by omega, by rw [show v - n = (v - (n + 1)) + 1 by omega]; exact h.2⟩
      refine ⟨fun {i x v} hi hx => ?_, fun h3 h4 h5 h6 => ?_⟩
      · cases i with
        | zero => have : tg = some x := by simpa [tagAt] using hi
                  rw [this, Option.bind_some, hx] at e; cases e; simp
        | succ i => have := up (ih1 (i := i) (by simpa [tagAt] using hi) hx); exact ⟨this.1, by rw [this.2]; congr 1; omega⟩
      · have := up (ih2 h3 h4 h5 h6); exact ⟨this.1, by rw [this.2]; congr 1; omega⟩
end
end Lachesis.GemmListener
