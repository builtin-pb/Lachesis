import Kernels.GemmListener.Place

/-! # What an event of the execution can be

`Acc` has the accesses that an action's record makes in its own thread, `UAcc` those of its units, each by its place. `World.Right.acc` and `World.Right.unit` say that every access of the execution is one of these, or a thread's read of what the host gave.
-/

namespace Lachesis.GemmListener
open Front

variable (k : KLaunch) (d : KDecoded)

/-- The block itself, or the other of its pair. -/
def Pair (c c' : Nat) : Prop := c' = c ∨ c' = bl k c (mate (rk k c))

/-- `op` updates no mbarrier. -/
def NoMb : Op Empty .thread → Prop | .rmw _ (.mb ..) .. | .rmw _ .mbInc .. => False | _ => True

/-- What action `x`, by lane `l` of warp `w` in block `c` after `m` meetings, does itself. -/
inductive Acc (c w l m : Nat) : Act → Access Loc Empty .thread → Prop
  | meetA {x s v} (hx : x.isMeet = true) : Acc c w l m x ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩
  | meetW {x s n v} (hx : x.isMeet = true) : Acc c w l m x ⟨[.meet c w full m], .read s (.wait (.reached n)) v⟩
  | cluA {v} : Acc c w l m (.clu true) ⟨[.cround (bl k c 0) 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v⟩
  | cluW {v} : Acc c w l m (.clu false) ⟨[.cround (bl k c 0) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩
  | barA {x id n v} (hx : x = .barArr id n ∨ x = .barSync id n) : Acc c w l m x ⟨[.bar c id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none v⟩
  | barW {id n v} {p : Nat} : Acc c w l m (.barSync id n) ⟨[.bar c id], .read (.strong .acquire .cta) (.wait (.past p)) v⟩
  /-- Tensor Memory given out and back: its word, its cells, and the byte through which a pair hands an address on. -/
  | tmem {x op} (hx : x = .alloc ∨ x = .relinquish ∨ x = .dealloc) (ho : NoMb op) : Acc c w l m x ⟨[pool k c], op⟩
  | cells {x fp op} (hx : x = .alloc ∨ x = .dealloc) (hn : fp ≠ []) (h : ∀ l ∈ fp, ∃ c' r q, Pair k c c' ∧ l = .cell c' r q) (ho : NoMb op) : Acc c w l m x ⟨fp, op⟩
  | hand {c' op} (hc : Pair k c c') (ho : NoMb op) : Acc c w l m .alloc ⟨[.hand c'], op⟩
  | ptrPut {n} : Acc c w l m .alloc ⟨by_ c ptrAt 4, .write .weak n⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Acc c w l m (.init o cnt) ⟨mb c o, .fresh n⟩
  | test {o odd rd s v} : Acc c w l m (.wait o odd rd s) ⟨mb c o, .read (.strong .relaxed s) (.test (.parity odd)) v⟩
  | query {o odd s v} : Acc c w l m (.query o odd s) ⟨mb c o, .read (.strong .relaxed s) (.test (.parity odd)) v⟩
  | wait {o odd rd s v} : Acc c w l m (.wait o odd rd s) ⟨mb c o, .read (.strong rd s) (.wait (.parity odd)) v⟩
  | arrive {r o tx wr s v} : Acc c w l m (.arrive r o tx wr s) ⟨mb (bl k c r) o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩
  | answer {s v u} : Acc c w l m (.answer s v) ⟨by_ c (respAt s) 16, .read .weak .ret u⟩
  | ptr {v} : Acc c w l m .ptr ⟨by_ c ptrAt 4, .read .weak .ret v⟩
  | scale {x fp v} (hx : (∃ n, x = .row n) ∨ ∃ n, x = .colOne n) (hf : fp ≠ [] ∧ ∀ l ∈ fp, Given k d l) : Acc c w l m x ⟨fp, .read .weak .ret v⟩
  | stage {i own n} : Acc c w l m (.stage i own) ⟨by_ c (scaleAt i) 4, .write .weak n⟩
  | cols {i j v} (hj : j < 4) : Acc c w l m (.cols i) ⟨by_ c (scaleAt (4 * i + j)) 4, .read .weak .ret v⟩
  | put {o j i own x n} (hx : x < 4) : Acc c w l m (.put o j i own) ⟨by_ c (o + 4 * x) 4, .write .weak n⟩

/-- What the units of action `x` do. -/
inductive UAcc (c l : Nat) : Act → Access Loc Nat .unit → Prop
  | tcld {a q v} (hq : q ∈ ldCells c l a) : UAcc c l (.tcld a) ⟨[q], .read .weak (.feed .tmem) v⟩
  | askW {s r n} (hr : r < 4) : UAcc c l (.ask s) ⟨by_ (bl k c r) (respAt s) 16, .write .weak n⟩
  | askE {s r v} (hr : r < 4) : UAcc c l (.ask s) (.signal (mb (bl k c r) (ansAt s)) (.mb 0 (-16)) v)
  | loadS {ds o o' a x y z s v} (hs : ∀ l ∈ s, Given k d l) : UAcc c l (.load ds o o' a x y z) ⟨s, .read .weak (.feed .src) v⟩
  | loadW {ds o o' a x y z r g} (hr : r ∈ ds) (hg : ∀ l ∈ g, l ∈ by_ (bl k c r) o 8192) : UAcc c l (.load ds o o' a x y z) ⟨g, .copy 0⟩
  | loadE {ds o o' a x y z r v} (hr : r ∈ ds) : UAcc c l (.load ds o o' a x y z) (.signal (mb (bl k c r) o') (.mb 0 (-(8192 : Nat))) v)
  | loadZ {ds o o' a x y z r f} (hr : r ∈ ds) (hf : ∀ l ∈ f, l ∈ by_ (bl k c r) o 8192) : UAcc c l (.load ds o o' a x y z) ⟨f, .write .weak 0⟩
  | storeS {q x y z s v} (hs : ∀ l ∈ s, l ∈ by_ c (bufAt q) 8192) : UAcc c l (.store q x y z) ⟨s, .read .weak (.feed .src) v⟩
  | storeW {q x y z g} (hg : ∀ l ∈ g, ∃ q1 < 128, ∃ q0 < 32, ∃ e < 2, Arr.out.at k x y z q1 q0 e = some l) : UAcc c l (.store q x y z) ⟨g, .copy 0⟩
  | mmaS {s a acc q h fp v} (hh : h < 2) (hf : ∀ l ∈ fp, l ∈ by_ (bl k c (lead (rk k c) + h)) (rowsAt s) 16384 ∨ l ∈ by_ (bl k c (lead (rk k c) + h)) (colsAt s) 8192) : UAcc c l (.mma s a acc q) ⟨fp, .read .weak (.feed .src) v⟩
  | mmaA {s a q h v} (hh : h < 2) : UAcc c l (.mma s a true q) ⟨accFp (bl k c (lead (rk k c) + h)) a, .read .weak (.feed .acc) v⟩
  | mmaW {s a acc q h n} (hh : h < 2) : UAcc c l (.mma s a acc q) ⟨accFp (bl k c (lead (rk k c) + h)) a, .write .weak n⟩
  | commit {o ds r v} (hr : r ∈ ds) : UAcc c l (.commit o ds) (.signal (mb (bl k c r) o) (.mb 1 0) v)

variable {k d} {c w l p m m' : Nat} {x : Act} {q q' : St} {r : Rec} {u j n : Nat}

theorem cells_ne (c : Nat) : cells c ≠ [] := fun h => by
  have : Loc.cell c 0 0 ∈ cells c := by unfold cells; simp
  rw [h] at this; cases this

/-- A stage of a meeting. -/
theorem met_acc {site arg : Nat} {ord : Bool} {told : Told} (hx : x.isMeet = true) {b : Access Loc Empty .thread} {st : List (Ev Loc)} (h : st ∈ met c w m site arg ord told) (hb : .acc b ∈ st) : Acc k d c w l m x b := by
  simp only [met, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Ev.acc.injEq] at hb <;> subst hb
  · exact .meetA hx
  · exact .meetW hx

theorem Did.acc (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) {b : Access Loc Empty .thread} {st : List (Ev Loc)} (hs : st ∈ r.own) (hb : .acc b ∈ st) : Acc k d c w l m x b := by
  have own : Pair k c c := .inl rfl
  have one {st' : List (List (Ev Loc))} {site arg : Nat} {ord : Bool} {told : Told} (hx : x.isMeet = true) (h : st ∈ met c w m site arg ord told ++ st') (h' : st ∈ st' → Acc k d c w l m x b) : Acc k d c w l m x b :=
    (List.mem_append.1 h).elim (met_acc hx · hb) h'
  cases h
  case arr => exact one rfl hs fun h => by simp at h; subst h; simp at hb; subst hb; exact .cluA
  case come => exact one rfl hs fun h => by simp at h; subst h; simp at hb; subst hb; exact .cluW
  case shfl | elect | wbar => exact met_acc rfl hs hb
  case barArr => exact one rfl hs fun h => by simp at h; subst h; simp at hb; subst hb; exact .barA (.inl rfl)
  case barSync => exact one rfl hs fun h => by simp at h; rcases h with rfl | rfl <;> simp at hb <;> subst hb <;> [exact .barA (.inr rfl); exact .barW]
  case tcld =>
    rcases List.mem_cons.1 hs with rfl | hs
    · simp at hb
    · exact met_acc rfl hs hb
  case tcwait => exact one rfl hs fun h => by simp at h; subst h; simp at hb
  case allocLane => exact one rfl hs fun h => by simp [allocLast] at h; subst h; simp at hb; subst hb; exact .meetW rfl
  case allocEven hc _ _ =>
    have hm : bl k c (rk k c + 1) = bl k c (mate (rk k c)) := by unfold mate; rw [ite_eq_left hc]
    refine one rfl hs fun h => ?_
    simp only [handWait, handPut, ptrPut, allocAgain, allocLast, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl | rfl | rfl | rfl) | h) | rfl | rfl
    case inl.inr => split at h <;> simp at h; subst h; simp at hb; subst hb; exact .hand own trivial
    all_goals simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    · exact .tmem (.inl rfl) trivial
    · refine .cells (.inl rfl) (by simp [cells_ne]) (fun l hl => ?_) trivial
      rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨r, -, q, -, rfl⟩ := mem_cells.1 hl
      · exact ⟨_, _, _, own, rfl⟩
      · exact ⟨_, _, _, .inr hm, rfl⟩
    · exact .hand own trivial
    · exact .hand own trivial
    · exact .ptrPut
    · exact .meetA rfl
    · exact .meetW rfl
  case allocOdd hc _ =>
    have hm : bl k c (rk k c - 1) = bl k c (mate (rk k c)) := by unfold mate; rw [ite_eq_right (by omega)]
    refine one rfl hs fun h => ?_
    simp only [handWait, handPut, ptrPut, allocAgain, allocLast, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb
    · exact .hand (.inr hm) trivial
    · exact .ptrPut
    · exact .hand (.inr hm) trivial
    · exact .meetA rfl
    · exact .meetW rfl
  case relinquish =>
    refine one rfl hs fun h => ?_
    rcases List.mem_append.1 h with h | h <;> split at h <;> simp at h <;> subst h <;> simp at hb <;> subst hb
    · exact .tmem (.inr (.inl rfl)) trivial
    · exact .tmem (.inr (.inl rfl)) trivial
  case dealloc =>
    refine one rfl hs fun h => ?_
    rcases List.mem_append.1 h with h | h <;> split at h <;> simp at h <;> subst h <;> simp at hb
    · rcases hb with rfl | rfl
      · exact .tmem (.inr (.inr rfl)) trivial
      · exact .cells (.inr rfl) (cells_ne _) (fun l hl => by obtain ⟨r, -, q, -, rfl⟩ := mem_cells.1 hl; exact ⟨_, _, _, own, rfl⟩) trivial
    · subst hb; exact .tmem (.inr (.inr rfl)) trivial
  case bad => simp at hs; rcases hs with rfl | rfl <;> simp at hb
  case badLd => simp at hs; rcases hs with rfl | rfl | rfl <;> simp at hb
  case loose => exact (‹q.ptr ≠ 0› h0).elim
  case init n hn => simp at hs; subst hs; simp at hb; subst hb; exact .init n hn
  case fence | commitG | waitRead => simp at hs; subst hs; simp at hb
  case wait => simp at hs; rcases hs with rfl | rfl <;> simp at hb <;> subst hb <;> [exact .test; exact .wait]
  case query => simp at hs; subst hs; simp at hb; subst hb; exact .query
  case arrive => simp at hs; subst hs; simp at hb; subst hb; exact .arrive
  case ask | load | store | mma | commit => simp at hs; subst hs; simp at hb
  case answer => simp at hs; subst hs; simp at hb; subst hb; exact .answer
  case ptr => simp at hs; subst hs; simp at hb; subst hb; exact .ptr
  case row hf _ _ => simp at hs; subst hs; simp at hb; subst hb; exact .scale (.inl ⟨_, rfl⟩) hf
  case colOne hf _ _ => simp at hs; subst hs; simp at hb; subst hb; exact .scale (.inr ⟨_, rfl⟩) hf
  case stage => simp at hs; subst hs; simp at hb; subst hb; exact .stage
  case cols =>
    simp only [List.mem_singleton] at hs; subst hs
    obtain ⟨⟨j, v⟩, hj, he⟩ := List.mem_map.1 hb
    cases he; exact .cols (List.mem_range.1 (List.of_mem_zip hj).1)
  case put =>
    simp only [List.mem_singleton] at hs; subst hs
    obtain ⟨⟨j, v⟩, hj, he⟩ := List.mem_map.1 hb
    cases he; exact .put (List.mem_range.1 (List.of_mem_zip hj).1)

/-- A unit stands under an issue; and what a copy writes, its unit read. -/
theorem Did.unit (h : Did k d c w l p m x q r m' q') (h0 : q.ptr = 0) {b : Access Loc Nat .unit} (hb : (r.unit[u]?).bind (·[j]?) = some b) :
    UAcc k d c l x b ∧ (∃ o, (r.own[0]?).bind (·[u]?) = some (.issue o)) ∧ ∀ n, b.op = .copy n → ∃ s v, (r.unit[u]?).bind (·[n]?) = some ⟨s, .read .weak (.feed .src) v⟩ := by
  have cell {a : Nat} {vs : List Val} {b : Access Loc Nat .unit} (hb : ([((ldCells c l a).zip vs).map fun (x, v) => (⟨[x], .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit)][u]?).bind (·[j]?) = some b) :
      u = 0 ∧ UAcc k d c l (.tcld a) b ∧ ∀ n, b.op ≠ .copy n := by
    rcases u with _ | u
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hb
      obtain ⟨⟨q, v⟩, hz, rfl⟩ := hb
      exact ⟨rfl, .tcld (List.of_mem_zip (List.mem_of_getElem? hz)).1, nofun⟩
    · simp at hb
  cases h
  case tcld => obtain ⟨rfl, h1, h2⟩ := cell hb; exact ⟨h1, ⟨_, rfl⟩, fun n h => (h2 n h).elim⟩
  case badLd => obtain ⟨rfl, h1, h2⟩ := cell hb; exact ⟨h1, ⟨_, rfl⟩, fun n h => (h2 n h).elim⟩
  case loose => exact (‹q.ptr ≠ 0› h0).elim
  case ask s n v =>
    simp only [List.getElem?_map] at hb
    rcases Nat.lt_or_ge u 4 with hu | hu
    · rw [List.getElem?_range hu] at hb
      refine ⟨?_, ⟨.tryCancel n, by simp [List.getElem?_range hu, List.getElem?_replicate, show List.replicate 4 (Ev.issue (AsyncOp.tryCancel n) : Ev Loc) = _ from rfl]; interval_cases u <;> rfl⟩, ?_⟩ <;> rcases j with _ | _ | j <;> simp at hb <;> subst hb
      · exact .askW hu
      · exact .askE hu
      · exact nofun
      · exact nofun
    · rw [List.getElem?_eq_none (by simpa using hu)] at hb; simp at hb
  case load ds o o' a x y z us hl hu =>
    obtain ⟨U, hU, hj⟩ := Option.bind_eq_some_iff.1 hb
    simp only at hU
    have hlt : u < ds.length := hl ▸ (List.getElem?_eq_some_iff.1 hU).1
    obtain ⟨U', hU', s, g, f, v, v', rfl, h1, h2, -⟩ := hu u _ (List.getElem?_eq_getElem hlt)
    rw [hU] at hU'; cases hU'
    have hr : ds[u] ∈ ds := List.getElem_mem hlt
    refine ⟨?_, ⟨.bulkMb, by simp [List.getElem?_replicate, hl, hlt]⟩, fun n hn => ?_⟩
    · rcases List.mem_append.1 (List.mem_of_getElem? hj) with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact .loadS h1
        · exact .loadW hr fun l hl => (h2 l).1 (.inl hl)
        · exact .loadE hr
      · split at h
        · cases h
        · obtain rfl := List.mem_singleton.1 h; exact .loadZ hr fun l hl => (h2 l).1 (.inr hl)
    · rcases List.mem_append.1 (List.mem_of_getElem? hj) with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> cases hn
        exact ⟨s, v, by simp [hU]⟩
      · split at h
        · cases h
        · obtain rfl := List.mem_singleton.1 h; cases hn
  case store hU =>
    obtain ⟨s, g, v, rfl, -, h1, h2⟩ := hU.bytes
    rcases u with _ | u <;> rcases j with _ | _ | j <;> simp at hb <;> subst hb
    · exact ⟨.storeS h1, ⟨_, rfl⟩, nofun⟩
    · exact ⟨.storeW h2, ⟨_, rfl⟩, fun n hn => by cases hn; exact ⟨s, v, rfl⟩⟩
  case mma s a acc q' u0 u1 hv0 hv1 _ =>
    have key {h : Nat} {U : List (Access Loc Nat .unit)} (hh : h < 2) (hU : MmaSum (bl k c (lead (rk k c) + h)) h (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a acc q' U) {b : Access Loc Nat .unit} (hb : b ∈ U) :
        UAcc k d c l (.mma s a acc q') b ∧ ∀ n, b.op ≠ .copy n := by
      obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := hU
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨⟨⟨fp, op⟩, v⟩, hz, rfl⟩ := List.mem_map.1 hb
        have := (List.of_mem_zip hz).1
        refine ⟨?_, nofun⟩
        simp only [readList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
        rcases this with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | this)
        · exact .mmaS hh fun l hl => .inl (hA l hl)
        · exact .mmaS (h := 0) (by decide) fun l hl => .inr (hB0 l hl)
        · exact .mmaS (h := 1) (by decide) fun l hl => .inr (hB1 l hl)
        · cases acc <;> simp only [↓reduceIte, Bool.false_eq_true] at this
          · cases this
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 this); exact .mmaA hh
      · obtain rfl := List.mem_singleton.1 hb; exact ⟨.mmaW hh, nofun⟩
    rcases u with _ | _ | u <;> simp at hb
    · obtain ⟨h1, h2⟩ := key (h := 0) (by decide) hv0 (List.mem_of_getElem? hb); exact ⟨h1, ⟨_, rfl⟩, fun n h => (h2 n h).elim⟩
    · obtain ⟨h1, h2⟩ := key (h := 1) (by decide) hv1 (List.mem_of_getElem? hb); exact ⟨h1, ⟨_, rfl⟩, fun n h => (h2 n h).elim⟩
  case commit o ds v =>
    simp only [List.getElem?_map, List.getElem?_zipIdx] at hb
    obtain ⟨U, hU, hj⟩ := Option.bind_eq_some_iff.1 hb
    simp only [Option.map_eq_some_iff] at hU
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hU
    rcases j with _ | j <;> simp at hj
    subst hj
    exact ⟨.commit (List.mem_of_getElem? hr), ⟨.commit, by simp [List.getElem?_replicate, (List.getElem?_eq_some_iff.1 hr).1]⟩, nofun⟩
  all_goals simp at hb

/-! ## The execution's events -/

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i i' : Nat} {x y : Entry} {e e' i0 : E}

/-- What an event of the list is: an event of its record, or an arrival at a meeting that is not over. -/
theorem Right.rcd (R : W.Right) {v : Ev Loc} (D : W.Do t i x j v e) : (∃ (rc : Rec) (n : Nat), W.Rcd t i x rc ∧ (rc.own[j]?).bind (·[n]?) = some v) ∨
    x.act.isMeet = true ∧ ((∃ o ins, v = .meet (.meet t.1 (wp t) full x.m) o ins) ∨ ∃ s u, v = .acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none u⟩) := by
  obtain ⟨i', rc, n, h, -, h2, h3⟩ := R.own D.ev
  cases h
  rcases h3 with ⟨h, -⟩ | ⟨y, h⟩ | ⟨y, h, h4, -, h5⟩
  · rw [D.tag] at h; cases h
  · have := h.tag.symm.trans D.tag; cases this; exact .inl ⟨rc, n, h, h2⟩
  · rw [D.tag] at h; cases h; exact .inr ⟨h4, h5⟩

/-- **An access of a thread's own** is its action's, or reads what the host gave. -/
theorem Right.acc (R : W.Right) {r : Thread k × Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t r j (.acc b)) :
    (∃ i x, r = (t, i) ∧ W.Do t i x j (.acc b) e ∧ Acc k d t.1 (wp t) (ln t) x.m x.act b) ∨
      (∃ v, b.op = .read .weak .ret v) ∧ b.fp ≠ [] ∧ ((∀ l ∈ b.fp, ∃ j, l = .byte par.name none j) ∨ ∀ l ∈ b.fp, Given k d l) := by
  obtain ⟨i, rc, n, rfl, -, h2, h3⟩ := R.own h
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
  have h4 := List.mem_of_getElem? h4
  have h5 := List.mem_of_getElem? h5
  rcases h3 with ⟨-, -, h3⟩ | ⟨x, h3⟩ | ⟨x, h3, h6, -, h7⟩
  · right
    rcases h3 with h3 | ⟨st', h3, h6⟩
    · rw [h3] at h4; cases h4
    · rw [h3] at h4; obtain rfl := List.mem_singleton.1 h4
      have := h6 _ h5
      unfold QuietEv at this
      split at this
      · rename_i heq; cases heq; exact ⟨⟨_, rfl⟩, this⟩
      · rename_i heq; cases heq
      · exact this.elim
  · obtain ⟨m, hd⟩ := h3.did
    exact .inl ⟨i, x, rfl, ⟨h3.tag, h⟩, hd.acc h3.ptr h4 h5⟩
  · rcases h7 with ⟨_, _, h7⟩ | ⟨s, v, h7⟩ <;> cases h7
    exact .inl ⟨i, x, rfl, ⟨h3, h⟩, .meetA h6⟩

/-- **A unit's access** is one of its action's; and what a copy writes, its unit read. `f` names the events of the unit by their numbers. -/
theorem Right.unit (R : W.Right) {b : Access Loc E .unit} (h : W.H.ev e = .unit i0 b) : ∃ (t : Thread k) (i : Nat) (x : Entry) (o : AsyncOp) (b0 : Access Loc Nat .unit) (f : Nat → E),
    W.Do t i x 0 (.issue o) i0 ∧ UAcc k d t.1 (ln t) x.act b0 ∧ b = ⟨b0.fp, b0.op.mapR f⟩ ∧ ∀ q, b.op = .copy q → ∃ s v, W.H.ev q = .unit i0 ⟨s, .read .weak (.feed .src) v⟩ := by
  obtain ⟨t, i, x, r, u, o, b0, U⟩ := World.unit_ R h
  obtain ⟨j, h3⟩ := U.unit
  obtain ⟨_, hd⟩ := U.rcd.did
  obtain ⟨g1, -, g3⟩ := hd.unit U.rcd.ptr h3
  have h2 := U.rcd.rec_; have h4 := U.name
  obtain ⟨fp, op⟩ := b
  obtain ⟨fp0, op0⟩ := b0
  obtain rfl : fp = fp0 := U.fp
  have hop : op.mapR W.name = op0.mapR (.unit t i u) := U.op
  have g4 : ∃ f : Nat → E, op = op0.mapR f := by
    cases op with
    | copy q => cases op0 <;> simp [Op.mapR] at hop; exact ⟨fun _ => q, rfl⟩
    | _ => cases op0 <;> simp [Op.mapR] at hop <;> simp [Op.mapR, hop] <;> exact ⟨e⟩
  obtain ⟨f, hf⟩ := g4
  refine ⟨t, i, x, o, ⟨fp, op0⟩, f, U.doo, g1, by rw [hf], fun q hq => ?_⟩
  simp only at hq; subst hq
  cases op0 <;> simp [Op.mapR] at hop
  obtain ⟨s, v, g5⟩ := g3 _ rfl
  have h10 := W.name_ev q
  rw [hop] at h10
  simp only [Prog.evAt, h2, Option.bind_some, g5, Option.map_some, Option.some.injEq] at h10
  cases hg : W.H.ev q with
  | init => rw [hg] at h10; cases h10
  | own => rw [hg] at h10; cases h10
  | unit i1 b1 =>
    rw [hg] at h10
    simp only [Event.mapE, Event.unit.injEq] at h10
    obtain rfl : i1 = i0 := World.name_inj (by rw [h4]; exact h10.1.symm)
    obtain ⟨fp1, op1⟩ := b1
    have h11 := h10.2
    cases op1 <;> simp [Op.mapR] at h11
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h11
    exact ⟨_, _, rfl⟩

end World
end Lachesis.GemmListener
