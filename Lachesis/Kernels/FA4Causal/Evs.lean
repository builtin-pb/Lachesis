import Kernels.FA4Causal.Play

/-! # What the accesses of an entry's record are -/

namespace Lachesis.FA4Causal
open Front Flow Exec

/-- The accesses of a thread's own in a record of action `a`, by their stage. -/
inductive OAcc (k : KLaunch) (q : Call) (c w l m : Nat) : Act → Nat → Access Loc Empty .thread → Prop
  | meetA {a j v} (hs : a.site.isSome) : OAcc k q c w l m a j ⟨[.meet c w full m], .rmw (if a.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩
  | meetW {a j n v} (hs : a.site.isSome) (hj : 1 ≤ j) : OAcc k q c w l m a j ⟨[.meet c w full m], .read (if a.ord then .strong .acquire .cta else .weak) (.wait (.reached n)) v⟩
  | barA {s b n ws u} : OAcc k q c w l m (.bar s b n ws) 2 ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none u⟩
  | barW {s b n} {u v : Val} : OAcc k q c w l m (.bar s b n true) 3 ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩
  | wg {s v} : OAcc k q c w l m (.regs s) 2 ⟨[.wg c (w / 4)], .rmw .weak (.wg s (32 * (w % 4) + l) (2 ^ 128 - 1)) none v⟩
  | room {s v} {b : Nat} (hl : l = 0) : OAcc k q c w l m (.alloc s) 2 ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
  | grant {s v} {b : Nat} (hl : l = 0) : OAcc k q c w l m (.alloc s) 3 ⟨cells c, .rmw .weak (.alloc b 16) none v⟩
  | handleW {s} {b : Nat} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) : OAcc k q c w l m (.alloc s) 4 ⟨by_ c handleAt 4, .write .weak (32 * b)⟩
  | relinq {s v} (hl : l = 0) : OAcc k q c w l m (.relinq s) 2 ⟨[.alloc c 1], .rmw .weak (.relinquish 0) none v⟩
  | free {s v} (hl : l = 0) : OAcc k q c w l m (.dealloc s) 2 ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩
  | freeCells {s v} (hl : l = 0) : OAcc k q c w l m (.dealloc s) 2 ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩
  | init {o} (n : MbCount) : OAcc k q c w l m (.init o n.1) 0 ⟨mb c o, .fresh n⟩
  | test {o b v} : OAcc k q c w l m (.wait o b) 0 ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity b)) v⟩
  | wait {o b v} : OAcc k q c w l m (.wait o b) 1 ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity b)) v⟩
  | arrive {o tx v} : OAcc k q c w l m (.arrive o tx) 0 ⟨mb c o, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (tx : Nat)) (some .ret) v⟩
  | told {n o v} (ho : o = answerAt ∨ o = answerAt + 8) : OAcc k q c w l m (.told n) 0 ⟨by_ c o 8, .read .weak .ret v⟩
  | handle {v} : OAcc k q c w l m .handle 0 ⟨by_ c handleAt 4, .read .weak .ret v⟩
  | ld {o v} : OAcc k q c w l m (.ld o) 0 ⟨by_ c (o l) 4, .read .weak .ret v⟩
  | st {o} {v : Nat} : OAcc k q c w l m (.st o) 0 ⟨by_ c (o l) 4, .write .weak v⟩
  | stv {o i} {v : Nat} (hi : i < 4) : OAcc k q c w l m (.stv o) 0 ⟨by_ c (o l + 4 * i) 4, .write .weak v⟩
  | stl {h b r} {v : Nat} {g : Fp} (hg : g.length = 4 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (q.lse + 4 * ((b * q.heads + h) * q.queries + r) + j) = some l) : OAcc k q c w l m (.stl h b r) 0 ⟨g, .write .weak v⟩

/-- The accesses of its unit, number `j`. -/
inductive UAcc (k : KLaunch) (q : Call) (c w l : Nat) : Act → Nat → Access Loc Nat .unit → Prop
  | loadR {o o' x col row h b s g z v} (hm : Moved k q c o x col row h b s g z) : UAcc k q c w l (.load o o' x col row h b) 0 ⟨s, .read .weak (.feed .src) v⟩
  | loadW {o o' x col row h b s g z} (hm : Moved k q c o x col row h b s g z) : UAcc k q c w l (.load o o' x col row h b) 1 ⟨g, .copy 0⟩
  | loadS {o o' x col row h b u} : UAcc k q c w l (.load o o' x col row h b) 2 (.signal (mb c o') (.mb 0 (-16384)) u)
  | loadZ {o o' x col row h b s g z} (hm : Moved k q c o x col row h b s g z) (hz : z ≠ []) : UAcc k q c w l (.load o o' x col row h b) 3 ⟨z, .write .weak 0⟩
  | storeR {o col row h b s g v} (hm : Laid k q c o col row h b s g) : UAcc k q c w l (.store o col row h b) 0 ⟨s, .read .weak (.feed .src) v⟩
  | storeW {o col row h b s g} (hm : Laid k q c o col row h b s g) : UAcc k q c w l (.store o col row h b) 1 ⟨g, .copy 0⟩
  | commit {o u} : UAcc k q c w l (.commit o) 0 (.signal (mb c o) (.mb 1 0) u)
  | askW {r} : UAcc k q c w l .ask 0 ⟨by_ c answerAt 16, .write .weak r⟩
  | askS {u} : UAcc k q c w l .ask 1 (.signal (mb c answered) (.mb 0 (-16)) u)
  | tcld {s a n i j v} (hi : i < n) : UAcc k q c w l (.tcld s a n) j ⟨[.cell c (32 * (w % 4) + l) (a + i)], .read .weak (.feed .tmem) v⟩
  | tcst {s a n i j} {v : Nat} (hi : i < n) : UAcc k q c w l (.tcst s a n) j ⟨[.cell c (32 * (w % 4) + l) (a + i)], .write .weak v⟩
  | scores {u s i j U a} (hU : Product c (128 * u) (rowsOf c (qAt u) i) (rowsOf c (kAt s) i) false (decide (i ≠ 0)) U) (ha : U[j]? = some a) : UAcc k q c w l (.scores u s i) j a
  | sums {u s i acc j U a} (hU : Product c (256 + 128 * u) (probOf c u i) (colsOf c (kAt s) i) true acc U) (ha : U[j]? = some a) : UAcc k q c w l (.sums u s i acc) j a

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem met_acc {k : KLaunch} {q : Call} {c w l m site arg : Nat} {told : Told} {a : Act} (hs : a.site.isSome) {j j' : Nat} {b : Access Loc Empty .thread} (h : ((met c w m site arg a.ord told)[j]?).bind (·[j']?) = some (.acc b)) : OAcc k q c w l m a j b := by
  rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp [met] at h
  · subst h; exact .meetA hs
  · subst h; exact .meetW hs le_rfl

theorem Did.oacc {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) {j j' : Nat} {b : Access Loc Empty .thread} (hb : (r.own[j]?).bind (·[j']?) = some (.acc b)) : OAcc k q c w l m a j b := by
  have two {site arg : Nat} {told : Told} (hs : a.site.isSome) {rest : List (List (Ev Loc))} (hb : ((met c w m site arg a.ord told ++ rest)[j]?).bind (·[j']?) = some (.acc b)) : OAcc k q c w l m a j b ∨ ∃ j0, j = j0 + 2 ∧ (rest[j0]?).bind (·[j']?) = some (.acc b) := by
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rw [List.getElem?_append_left (by simpa [met] using hj)] at hb; exact .inl (met_acc hs hb)
    · rw [List.getElem?_append_right (by simpa [met] using hj)] at hb; exact .inr ⟨j - 2, by omega, by simpa [met] using hb⟩
  cases h with
  | shfl | elect | wbar | vote => exact met_acc rfl hb
  | @bar site b' n ws told u v =>
    rw [List.append_assoc] at hb
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · rcases j0 with _ | j0
      · rcases j' with _ | j' <;> simp at h; subst h; exact .barA
      · cases ws
        · simp at h
        · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h; subst h; exact .barW
  | regs =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h; subst h; exact .wg
  | allocLane =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp [allocLast] at h; subst h; exact .meetW rfl (by omega)
  | allocLead hl hb0 =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · rcases j0 with _ | _ | _ | _ | _ | j0 <;> rcases j' with _ | j' <;> simp [allocLast, allocAgain] at h <;> subst h
      · exact .room hl
      · exact .grant hl
      · exact .handleW hl hb0
      · exact .meetA rfl
      · exact .meetW rfl (by omega)
  | relinq =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · split at h
      · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h; subst h; exact .relinq ‹_›
      · simp at h
  | dealloc =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · split at h
      · rcases j0 with _ | j0 <;> rcases j' with _ | _ | j' <;> simp at h <;> subst h
        · exact .free ‹_›
        · exact .freeCells ‹_›
      · simp at h
  | tcld | tcst =>
    rcases j with _ | j
    · rcases j' with _ | j' <;> simp at hb
    · rw [List.getElem?_cons_succ] at hb
      have := met_acc (k := k) (q := q) (l := l) (a := .tcwait 0 true) rfl hb
      cases this with
      | meetA _ => exact .meetA rfl
      | meetW _ h' => exact .meetW rfl (by omega)
  | tcwait =>
    rcases two rfl hb with h | ⟨j0, rfl, h⟩
    · exact h
    · rcases j0 with _ | j0 <;> rcases j' with _ | j' <;> simp at h
  | init n hn => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; subst hn; exact .init n
  | wait => rcases j with _ | _ | j <;> rcases j' with _ | j' <;> simp at hb <;> subst hb <;> [exact .test; exact .wait]
  | arrive => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; exact .arrive
  | told => rcases j with _ | j <;> rcases j' with _ | _ | j' <;> simp at hb <;> subst hb <;> [exact .told (.inl rfl); exact .told (.inr rfl)]
  | handle => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; exact .handle
  | ld => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; exact .ld
  | st => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; exact .st
  | stv hv =>
    rcases j with _ | j <;> simp at hb
    obtain ⟨i, v, hz, rfl⟩ := hb
    exact .stv (List.mem_range.1 (List.of_mem_zip (List.mem_of_getElem? hz)).1)
  | stl hg => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb; subst hb; exact .stl hg
  | _ => rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hb

theorem Did.uacc {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) {n j : Nat} {b : Access Loc Nat .unit} (hb : (r.unit[n]?).bind (·[j]?) = some b) : n = 0 ∧ UAcc k q c w l a j b := by
  cases h with
  | load hm =>
    rcases n with _ | n <;> simp at hb
    refine ⟨rfl, ?_⟩
    rcases j with _ | _ | _ | j <;> simp at hb
    · subst hb; exact .loadR hm
    · subst hb; exact .loadW hm
    · subst hb; exact .loadS
    · split at hb
      · simp at hb
      · rename_i hz
        rcases j with _ | j <;> simp at hb; subst hb; exact .loadZ hm (by simpa using hz)
  | store hm => rcases n with _ | n <;> rcases j with _ | _ | j <;> simp at hb <;> subst hb <;> [exact ⟨rfl, .storeR hm⟩; exact ⟨rfl, .storeW hm⟩]
  | commit => rcases n with _ | n <;> rcases j with _ | j <;> simp at hb; subst hb; exact ⟨rfl, .commit⟩
  | ask => rcases n with _ | n <;> rcases j with _ | _ | j <;> simp at hb <;> subst hb <;> [exact ⟨rfl, .askW⟩; exact ⟨rfl, .askS⟩]
  | tcld hv =>
    rcases n with _ | n <;> simp at hb
    obtain ⟨x, v, hz, rfl⟩ := hb
    have h1 := (List.of_mem_zip (List.mem_of_getElem? hz)).1
    unfold rowCells at h1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
    exact ⟨rfl, .tcld (List.mem_range.1 hi)⟩
  | tcst hv =>
    rcases n with _ | n <;> simp at hb
    obtain ⟨x, v, hz, rfl⟩ := hb
    have h1 := (List.of_mem_zip (List.mem_of_getElem? hz)).1
    unfold rowCells at h1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
    exact ⟨rfl, .tcst (List.mem_range.1 hi)⟩
  | scores hU => rcases n with _ | n <;> simp at hb; exact ⟨rfl, .scores hU hb⟩
  | sums hU => rcases n with _ | n <;> simp at hb; exact ⟨rfl, .sums hU hb⟩
  | _ => simp at hb


theorem mem_plate {c a : Nat} {l : Loc} (h : l ∈ plate c a) : ∃ r n, r < 128 ∧ n < 128 ∧ l = .cell c r (a + n) := by
  unfold plate at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨r, hr, n, hn, h⟩ := h; exact ⟨r, n, hr, hn, h.symm⟩
/-- What the accesses of a product are. -/
theorem Product.cases {c a : Nat} {A B : Fp} {tmem acc : Bool} {U : List (Access Loc Nat .unit)} (h : Product c a A B tmem acc U) {j : Nat} {b : Access Loc Nat .unit} (hb : U[j]? = some b) :
    (∃ v, b = ⟨A, .read .weak (.feed (if tmem then .tmem else .src)) v⟩) ∨ (∃ v, b = ⟨B, .read .weak (.feed .src) v⟩) ∨ (acc = true ∧ ∃ v, b = ⟨plate c a, .read .weak (.feed .acc) v⟩) ∨ ∃ n, b = ⟨plate c a, .write .weak n⟩ := by
  obtain ⟨vA, vB, vC, ws, f, -, rfl, -⟩ := h
  have := List.mem_of_getElem? hb
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with ((rfl | rfl) | h) | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · split at h
    · rename_i ha; exact .inr (.inr (.inl ⟨ha, _, List.mem_singleton.1 h⟩))
    · cases h
  · exact .inr (.inr (.inr ⟨_, rfl⟩))

/-- Event `e` is access number `j` of the unit that entry `x`'s record `i` issued by `i0`. -/
structure Work (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Item) (i j : Nat) (c : AsyncOp) (b : Access Loc Nat .unit) (b' : Access Loc E .unit) (i0 e : E) : Prop where
  issue : Do k q runs P ts F' H t x i 0 (.issue c) i0
  ev : H.ev e = .unit i0 b'
  acc : UAcc k q t.1 (wp t) (ln t) x.act j b
  fp : b'.fp = b.fp
  read : ∀ s q v, b.op = .read s q v → b'.op = .read s q v
  write : ∀ s n, b.op = .write s n → b'.op = .write s n
  rmw : ∀ s q w v, b.op = .rmw s q w v → b'.op = .rmw s q w v
  copy : ∀ q', b.op = .copy q' → ∃ e' b1' b1, b'.op = .copy e' ∧ H.ev e' = .unit i0 b1' ∧ UAcc k q t.1 (wp t) (ln t) x.act q' b1 ∧ b1'.fp = b1.fp ∧ ∀ s q v, b1.op = .read s q v → b1'.op = .read s q v
  writes : b'.op.writes = b.op.writes
  uniq : ∀ {e' b1'}, H.ev e' = .unit i0 b1' → ∃ j' b1, UAcc k q t.1 (wp t) (ln t) x.act j' b1 ∧ b1'.op.obj = b1.op.obj ∧ (j' = j → e' = e)

theorem Did.issue {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) (hu : r.unit ≠ []) {n : Nat} {y : Ev Loc} (hy : (r.own[0]?).bind (·[n]?) = some y) : ∃ op, r.own[0]? = some [.issue op] ∧ y = .issue op := by
  cases h <;> first | exact (hu rfl).elim | (rcases n with _ | n <;> simp at hy; subst hy; exact ⟨_, rfl, rfl⟩)

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' : Nat} {x x' : Item} {r r' : Rec} {e e' i0 : E} {y y' : Ev Loc}
include W

/-- **What an access of a thread's own is**: its entry's, a read of a byte that stays, or a meeting's. -/
theorem evo {rr : Thread k × Nat} {b : Access Loc Empty .thread} (hev : H.ev e = .own t rr j (.acc b)) : (∃ x i, rr = (t, i) ∧ Do k q runs P ts F' H t x i j (.acc b) e ∧ OAcc k q t.1 (wp t) (ln t) x.m x.act j b) ∨
    ((∃ v, b.op = .read .weak .ret v) ∧ b.fp ≠ [] ∧ ∀ l ∈ b.fp, Fixed l) ∨ b.fp = [] ∨ ∀ l ∈ b.fp, ∃ c w m, l = .meet c w full m := by
  obtain ⟨i, r, rfl, hr, j', hj⟩ := W.V.of_own hev
  by_cases hE : b.fp = []
  · exact .inr (.inr (.inl hE))
  by_cases hy : Real r (.acc b)
  · rcases W.planned hev hr hy with ⟨-, h | ⟨st, h, hq⟩⟩ | ⟨x, hs⟩
    · rw [h] at hj; simp at hj
    · right; left
      rw [h] at hj; rcases j with _ | j <;> simp at hj
      have := hq _ (List.mem_of_getElem? hj)
      obtain ⟨fp, op⟩ := b
      unfold QuietEv at this; split at this
      · rename_i heq; cases heq; exact ⟨⟨_, rfl⟩, this⟩
      · rename_i heq; cases heq
      · exact this.elim
    · exact .inl ⟨x, i, rfl, ⟨⟨r, hs⟩, hev⟩, hs.is.oacc hj⟩
  · right; right; right
    intro l hl
    by_contra hn
    exact hy (.inl ⟨b, rfl, l, hl, fun c w m e => hn ⟨c, w, m, e⟩⟩)

/-- **What an asynchronous access is**: its entry's, or a cell's of a load or store whose meeting is not over. -/
theorem evu {b' : Access Loc E .unit} (hev : H.ev e = .unit i0 b') : (∃ t x i j c b, Work k q runs P ts F' H t x i j c b b' i0 e) ∨ (∀ l ∈ b'.fp, ∃ c r p, l = .cell c r p) ∧ ∃ (t : Thread k) (i : Nat) (y : Ev Loc) (r : Rec), H.ev i0 = .own t (t, i) 0 y ∧ (runs t)[i]? = some r ∧ ¬∃ x, Seen k q runs P ts F' t i x r := by
  obtain ⟨t, i, n, j, r, y, b0, h0, hr, hy, hb, hfp, h3, h4, h5, hw, hall, hcp⟩ := W.V.of_unit hev
  have hu : r.unit ≠ [] := fun h => by rw [h] at hb; cases hb
  by_cases hs : ∃ x, Seen k q runs P ts F' t i x r
  · obtain ⟨x, hs⟩ := hs
    obtain ⟨op, h6, rfl⟩ := hs.is.issue hu hy
    obtain ⟨rfl, ha⟩ := hs.is.uacc hb
    refine .inl ⟨t, x, i, j, op, b0, ⟨⟨r, hs⟩, h0⟩, hev, ha, hfp, h3, h4, h5, fun q hq => ?_, hw, fun {e'} {b1'} he' => ?_⟩
    · obtain ⟨e', b1', b1, h7, h8, h9, h10, h11⟩ := hcp q hq
      exact ⟨e', b1', b1, h7, h8, (hs.is.uacc h9).2, h10, h11⟩
    · obtain ⟨j', b1, h7, -, -, -, ⟨-, h8⟩, h9⟩ := hall he'
      exact ⟨j', b1, (hs.is.uacc h7).2, h8, h9⟩
  · refine .inr ⟨fun l hl => ?_, t, i, y, r, h0, hr, hs⟩
    by_contra hn
    obtain ⟨u, h6, h7⟩ := Option.bind_eq_some_iff.1 hb
    rcases W.planned h0 hr (.inr ⟨u, List.mem_of_getElem? h6, b0, List.mem_of_getElem? h7, l, hfp ▸ hl, fun c r p e => hn ⟨c, r, p, e⟩⟩) with h | h
    · exact hu h.1
    · exact hs h
end Play
end Lachesis.FA4Causal
