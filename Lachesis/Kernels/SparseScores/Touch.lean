import Kernels.SparseScores.Count
import Kernels.SparseScores.Acts

/-! # The accesses of each action -/

namespace Lachesis.SparseScores.Pf
open Front

/-- The stage of an action's meeting. -/
def Act.at_ : Act → Nat | .tcld .. => 1 | _ => 0

variable (k : KLaunch)

/-- The accesses that an action's record makes in its own thread, each with its stage. -/
inductive Acc (c w l m : Nat) : Act → Nat → Access Loc Empty .thread → Prop
  | come {a v} (h : a.site.isSome) : Acc c w l m a a.at_ ⟨[.meet c w full m], .rmw (if a.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩
  | heard {a v} (h : a.site.isSome) : Acc c w l m a (a.at_ + 1) ⟨[.meet c w full m], .read (if a.ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩
  | again {p j v} (hl : l = 0) (hj : j = 5) : Acc c w l m (.alloc p) j ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none v⟩
  | last {p j v} (hj : j = if l = 0 then 6 else 2) : Acc c w l m (.alloc p) j ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩
  | barA {p b n v} : Acc c w l m (.bar p b n) 2 ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none v⟩
  | barW {p b n v} {q : Nat} : Acc c w l m (.bar p b n) 3 ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past q)) v⟩
  | regs {p v} : Acc c w l m (.regs p) 2 ⟨[.wg c (w / 4)], .rmw .weak (.wg p (32 * (w % 4) + l) (2 ^ 128 - 1)) none v⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Acc c w l m (.init o cnt) 0 ⟨mb c o, .fresh n⟩
  | test {o q v} : Acc c w l m (.wait o q) 0 ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity q)) v⟩
  | wait {o q v} : Acc c w l m (.wait o q) 1 ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity q)) v⟩
  | arrive {o n tx v} : Acc c w l m (.arrive o n tx) 0 ⟨mb c o, .rmw (.strong (.relaxed, .release) .cta) (.mb n (tx : Nat)) (some .ret) v⟩
  | ld {o v} : Acc c w l m (.ld o) 0 ⟨by_ c (o l) 4, .read .weak .ret v⟩
  | stv {o i n} (hi : i < 4) : Acc c w l m (.stv o) 0 ⟨by_ c (o l + 4 * i) 4, .write .weak n⟩
  | ptr {v} : Acc c w l m .ptr 0 ⟨by_ c ptrAt 4, .read .weak .ret v⟩
  | grant {p v b} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v = some true → v.fits b 16 = true) : Acc c w l m (.alloc p) 2 ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
  | cells {p v b} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) : Acc c w l m (.alloc p) 3 ⟨Pf.cells c, .rmw .weak (.alloc b 16) none v⟩
  | ptrPut {p b} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) : Acc c w l m (.alloc p) 4 ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩
  | free {p v} (hl : l = 0) : Acc c w l m (.dealloc p) 2 ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩
  | freeCells {p v} (hl : l = 0) : Acc c w l m (.dealloc p) 2 ⟨Pf.cells c, .rmw .weak (.dealloc 0 0 16) none v⟩
  | put {x v g} (hg : g.length = 2 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (x + j) = some l) : Acc c w l m (.put x) 0 ⟨g, .write .weak v⟩

section
variable {k : KLaunch} {c w l m : Nat} {a : Act} {r : Rec} {i j : Nat} {b : Access Loc Empty .thread}

theorem Did.acc (h : Did k c w l m a r) (hm : (r.own[i]?).bind (·[j]?) = some (.acc b)) : Acc k c w l m a i b := by
  cases h
  case shfl | elect | wbar | tcwait =>
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl
  case regs => rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .regs
  case bar => rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .barA | exact .barW
  case tcld => rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl
  case init n hn => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .init n hn
  case fence => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm
  case wait => rcases i with _ | _ | i <;> rcases j with _ | j <;> simp at hm <;> subst hm <;> [exact .test; exact .wait]
  case arrive => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .arrive
  case load | mma => rcases i with _ | i <;> rcases j with _ | _ | j <;> simp at hm
  case commit => rcases i with _ | i <;> rcases j with _ | _ | j <;> simp at hm
  case cp us hl hu =>
    rcases i with _ | i
    · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
      cases h1; have := List.mem_of_getElem? h2; simp at this
    · simp at hm
  case ld => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .ld
  case ptr => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .ptr
  case put hg => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .put hg
  case stv vs hv =>
    rcases i with _ | i <;> simp at hm
    obtain ⟨p, v, hz, he⟩ := hm
    subst he
    exact .stv (List.mem_range.1 (List.of_mem_zip (List.mem_of_getElem? hz)).1)
  case allocLane hl =>
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, allocLast] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .last (by simp [hl])
  case allocLead v0 u x v b hl hb hf =>
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, allocLast, allocAgain] at hm <;> subst hm
    all_goals first
      | exact .come rfl | exact .heard rfl | exact .grant hl hb hf | exact .cells hl hb | exact .ptrPut hl hb | exact .again hl rfl | exact .last (by simp [hl])
  case dealloc =>
    by_cases hl : l = 0 <;> rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, hl] at hm <;> subst hm
    all_goals first | exact .come rfl | exact .heard rfl | exact .free hl | exact .freeCells hl

theorem mem_cells {c : Nat} {l : Loc} : l ∈ cells c ↔ ∃ r < 128, ∃ q < 512, l = .cell c r q := by
  unfold cells; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, h, q, h', e⟩ => ⟨r, h, q, h', e.symm⟩, fun ⟨r, h, q, h', e⟩ => ⟨r, h, q, h', e.symm⟩⟩
theorem put_heap {x : Nat} {g : Fp} (hg : g.length = 2 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (x + j) = some l) {l' : Loc} (h : l' ∈ g) : ∃ j < 2, k.allocLoc 1 (x + j) = some l' ∧ ∃ i o, l' = .heap i o := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  have h1 := hg.2 j _ hj
  obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte h1
  exact ⟨j, by have := (List.getElem?_eq_some_iff.1 hj).1; omega, h1, _, _, e⟩

/-- A place that is no byte of shared memory, no cell and no byte of the host's is all of its access. -/
theorem Acc.word {l' : Loc} (h : Acc k c w l m a i b) (hl : l' ∈ b.fp) (h1 : ∀ c o, l' ≠ sm c o) (h2 : ∀ c r q, l' ≠ .cell c r q) (h3 : ∀ i o, l' ≠ .heap i o) : b.fp = [l'] := by
  have nb {c o n : Nat} (h : l' ∈ by_ c o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact h1 _ _ h
  have nc {c : Nat} (h : l' ∈ Pf.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; exact h2 _ _ _ h
  cases h
  case cells | freeCells => exact (nc hl).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg hl; exact (h3 _ _ h).elim
  all_goals rw [List.mem_singleton.1 hl]

/-- What is done at the word of one of the block's barriers. -/
theorem Acc.at_bar {c' : Nat} {b' : Fin 16} (h : Acc k c w l m a i b) (hl : b.fp = [.bar c' b']) : c' = c ∧ ∃ p n, a = .bar p b' n ∧
    ((i = 2 ∧ ∃ v, b.op = .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none v) ∨ i = 3 ∧ ∃ (q : Nat) (v : Val), b.op = .read (.strong .acquire .cta) (.wait (.past q)) v) := by
  have nb {c o n' : Nat} (h : by_ c o n' = [.bar c' b']) : False := by
    obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.bar c' b' ∈ by_ c o n' by rw [h]; exact List.mem_singleton_self _)
    rw [sm_eq] at h; cases h
  have nc {c : Nat} (h : Loc.bar c' b' ∈ Pf.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
  cases h
  case barA p b n v => cases hl; exact ⟨rfl, p, n, rfl, .inl ⟨rfl, v, rfl⟩⟩
  case barW p b n v q => cases hl; exact ⟨rfl, p, n, rfl, .inr ⟨rfl, q, v, rfl⟩⟩
  case cells | freeCells => exact (nc (show Loc.bar c' b' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg (show Loc.bar c' b' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _); cases h
  all_goals cases hl

theorem Acc.come_str {c' w' m' : Nat} {s : Strength (Rd × Wr)} {v : Val} (h : Acc k c w l m a i ⟨[.meet c' w' full m'], .rmw s .rendezvousArrive none v⟩) : s = if a.ord then .strong (.relaxed, .release) .cta else .weak := by
  generalize hb : (⟨[.meet c' w' full m'], .rmw s .rendezvousArrive none v⟩ : Access Loc Empty .thread) = b at h
  cases h <;> simp only [Access.mk.injEq, Op.rmw.injEq, reduceCtorEq, false_and, and_false] at hb
  case come => exact hb.2.1
  case again => exact hb.2.1

/-- What is done at a meeting's word. -/
theorem Acc.at_meet {c' w' m' : Nat} (h : Acc k c w l m a i b) (hl : b.fp = [.meet c' w' full m']) : a.site.isSome ∧ c' = c ∧ w' = w ∧ m' = m := by
  have nb {c o n : Nat} (h : by_ c o n = [.meet c' w' full m']) : False := by
    obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.meet c' w' full m' ∈ by_ c o n by rw [h]; exact List.mem_singleton_self _)
    rw [sm_eq] at h; cases h
  have nc {c : Nat} (h : Loc.meet c' w' full m' ∈ Pf.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
  cases h
  case come h | heard h => cases hl; exact ⟨h, rfl, rfl, rfl⟩
  case again | last => cases hl; exact ⟨rfl, rfl, rfl, rfl⟩
  case cells | freeCells => exact (nc (show Loc.meet c' w' full m' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  case put hg => obtain ⟨_, -, -, _, _, h⟩ := put_heap hg (show Loc.meet c' w' full m' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _); cases h
  all_goals cases hl
end

/-- The accesses that an action's asynchronous work makes: number `j` of unit `u`. -/
inductive UAcc (c w l : Nat) : Act → Nat → Nat → Access Loc Nat .unit → Prop
  | tcld {p A j q v} (hq : q ∈ rowCells c w l A) : UAcc c w l (.tcld p A) 0 j ⟨[q], .read .weak (.feed .tmem) v⟩
  | loadS {n o o' v s} (hs : ∀ l ∈ s, (∃ i b, l = .heap i b) ∧ ¬OutByte k l) : UAcc c w l (.load n o o') 0 0 ⟨s, .read .weak (.feed .src) v⟩
  | loadW {n o o' g} (hg : ∀ l ∈ g, l ∈ by_ c o n) : UAcc c w l (.load n o o') 0 1 ⟨g, .copy 0⟩
  | loadE {n o o' v} : UAcc c w l (.load n o o') 0 2 (.signal (mb c o') (.mb 0 (-(n : Nat))) v)
  | loadZ {n o o' z} (hz : ∀ l ∈ z, l ∈ by_ c o n) (hn : z ≠ []) : UAcc c w l (.load n o o') 0 3 ⟨z, .write .weak 0⟩
  | cpS {o col q v s} (hq : q < 4) (hn : s ≠ []) (hs : ∀ l ∈ s, l ∈ by_ c o 512) : UAcc c w l (.cp o col) q 0 ⟨s, .read .weak (.feed .src) v⟩
  | cpW {o col q} (hq : q < 4) : UAcc c w l (.cp o col) q 1 ⟨(List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * q + r) (col + j), .copy 0⟩
  | mma {sq sk g acc U j b} (hU : MmaUnit c sq sk g acc U) (hj : U[j]? = some b) : UAcc c w l (.mma sq sk g acc) 0 j b
  | commit {o v} : UAcc c w l (.commit o) 0 0 (.signal (mb c o) (.mb 1 0) v)

section
variable {k : KLaunch} {c w l m : Nat} {a : Act} {r : Rec} {u j : Nat} {b : Access Loc Nat .unit}

theorem Did.uacc (h : Did k c w l m a r) (hm : (r.unit[u]?).bind (·[j]?) = some b) : UAcc k c w l a u j b := by
  cases h
  case tcld vs hv =>
    rcases u with _ | u
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hm
      obtain ⟨⟨q, v⟩, hz, rfl⟩ := hm
      exact .tcld (List.of_mem_zip (List.mem_of_getElem? hz)).1
    · simp at hm
  case load v u' s g z hs hw ha =>
    rcases u with _ | u
    swap; · simp at hm
    rcases j with _ | _ | _ | j
    · simp at hm; subst hm; exact .loadS hs
    · simp at hm; subst hm; exact .loadW fun l h => (hw l).1 (.inl h)
    · simp at hm; subst hm; exact .loadE
    · by_cases hz : z = []
      · subst hz; simp at hm
      · rcases j with _ | j <;> simp [hz] at hm
        subst hm; exact .loadZ (fun l h => (hw l).1 (.inr h)) hz
  case commit => rcases u with _ | u <;> rcases j with _ | j <;> simp at hm; subst hm; exact .commit
  case mma hU => rcases u with _ | u <;> simp at hm; exact .mma hU hm
  case cp o col us hl hu =>
    obtain ⟨U, hU, hb⟩ := Option.bind_eq_some_iff.1 hm
    have hlt : u < 4 := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hU).1
    obtain ⟨v, s, h1, h2, h3⟩ := hu u hlt
    simp only at hU
    rw [h1] at hU; cases hU
    rcases j with _ | _ | j <;> simp [cpUnit] at hb <;> subst hb
    · exact .cpS hlt h2 h3
    · exact .cpW hlt
  all_goals simp at hm

/-- An asynchronous access is of shared memory, of cells, or of global memory. -/
theorem UAcc.place {l' : Loc} (h : UAcc k c w l a u j b) (hl : l' ∈ b.fp) : (∃ o, l' = sm c o) ∨ (∃ r q, l' = .cell c r q) ∨ ∃ i o, l' = .heap i o := by
  have by1 {o n : Nat} (h : l' ∈ by_ c o n) : ∃ o, l' = sm c o := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact ⟨_, h⟩
  cases h with
  | tcld hq => rw [List.mem_singleton.1 hl]; unfold rowCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; exact .inr (.inl ⟨_, _, rfl⟩)
  | loadS hs => exact .inr (.inr (hs _ hl).1)
  | loadW hg | loadZ hg => exact .inl (by1 (hg _ hl))
  | loadE | commit => exact .inl (by1 hl)
  | cpS _ _ hs => exact .inl (by1 (hs _ hl))
  | cpW => simp only [List.mem_flatMap, List.mem_map] at hl; obtain ⟨_, -, _, -, rfl⟩ := hl; exact .inr (.inl ⟨_, _, rfl⟩)
  | mma hU hj =>
    obtain ⟨rs, ds, n, rfl, -, hds, hrs⟩ := hU.parts
    have cell (h : l' ∈ ds) : ∃ r q, l' = Loc.cell c r q := by obtain ⟨r, -, q, -, h⟩ := (hds _).1 h; exact ⟨_, _, h⟩
    rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
    · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
      rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · obtain ⟨o, h, -⟩ := h _ hl; exact .inl ⟨_, h⟩
      · exact .inr (.inl (cell ((h _).1 hl)))
      · right; left
        rcases h with h | h <;> rw [h] at hl
        · unfold scaleA at hl; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, _, rfl⟩
        · unfold scaleB at hl; simp only [List.mem_flatMap, List.mem_map] at hl; obtain ⟨_, -, _, -, rfl⟩ := hl; exact ⟨_, _, rfl⟩
    · obtain rfl := List.mem_singleton.1 hj; exact .inr (.inl (cell hl))
end
end Lachesis.SparseScores.Pf
