import Kernels.MoeGemmSecond.Count
import Kernels.MoeGemmSecond.Acts

/-! # The accesses of each action -/

namespace Lachesis.MoeGemmSecond
open Front

/-- The stage of an action's meeting. -/
def Act.at_ : Act → Nat | .tcld .. => 1 | _ => 0

variable (k : KLaunch) (d : KDecoded)

/-- The accesses that an action's record makes in its own thread, each with its stage. -/
inductive Acc (c w l m : Nat) : Act → Nat → Access Loc Empty .thread → Prop
  | come {a v} (h : a.site.isSome) : Acc c w l m a a.at_ ⟨[.meet c w full m], .rmw (if a.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩
  | heard {a v} (h : a.site.isSome) : Acc c w l m a (a.at_ + 1) ⟨[.meet c w full m], .read (if a.ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) v⟩
  | again {p j v} (hl : l = 0) (hj : 2 < j) : Acc c w l m (.alloc p) j ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none v⟩
  | last {p j v} (hj : 1 < j) : Acc c w l m (.alloc p) j ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩
  | roundA {o p n v} : Acc c w l m (.clu (some o) p n) 2 ⟨[.cround (ld c) n], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v⟩
  | roundW {p n v} : Acc c w l m (.clu none p n) 2 ⟨[.cround (ld c) n], .read (.strong .acquire .cluster) (.wait (.reached 512)) v⟩
  | barA {p eight v} : Acc c w l m (.bar p eight) 2 ⟨[.bar c (barId eight)], .rmw (.strong (.relaxed, .release) .cta) (.bar (barCount eight, none) 0 (barSize eight) 1) none v⟩
  | barW {p eight v} {n : Nat} : Acc c w l m (.bar p eight) 3 ⟨[.bar c (barId eight)], .read (.strong .acquire .cta) (.wait (.past n)) v⟩
  | mat {p o fp n} (hf : fp ∈ stFps c l o) : Acc c w l m (.stmat p o) 2 ⟨fp, .write .weak n⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Acc c w l m (.init o cnt) 0 ⟨mb c o, .fresh n⟩
  | test {o q rd s v} : Acc c w l m (.wait o q rd s) 0 ⟨mb c o, .read (.strong .relaxed s) (.test (.parity q)) v⟩
  | wait {o q rd s v} : Acc c w l m (.wait o q rd s) 1 ⟨mb c o, .read (.strong rd s) (.wait (.parity q)) v⟩
  | arrive {c' o tx wr s v} : Acc c w l m (.arrive c' o tx wr s) 0 ⟨mb c' o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩
  | ld {o v} : Acc c w l m (.ld o) 0 ⟨by_ c (o l) 4, .read .weak .ret v⟩
  | stv {o i n} (hi : i < 4) : Acc c w l m (.stv o) 0 ⟨by_ c (o l + 4 * i) 4, .write .weak n⟩
  | ptr {v} : Acc c w l m .ptr 0 ⟨by_ c ptrAt 4, .read .weak .ret v⟩
  | grant {p v b} (hl : l = 0) (hc : c % 2 = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v = some true → v.fits b 16 = true) : Acc c w l m (.alloc p) 2 ⟨[pairAlloc c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
  | cells {p j v b} (hl : l = 0) (hc : c % 2 = 0) (hb : 32 * b % 2 ^ 32 = 0) (hj : 1 < j) : Acc c w l m (.alloc p) j ⟨MoeGemmSecond.cells c ++ MoeGemmSecond.cells (c + 1), .rmw .weak (.alloc b 16) none v⟩
  | handW {p j q v} (hl : l = 0) (hj : 1 < j) (hn : q = .ne → c % 2 = 1) : Acc c w l m (.alloc p) j ⟨[.hand (MoeGemmSecond.ld c)], .read (.strong .relaxed .cluster) (.wait (.cmp q 8 false 0 false)) v⟩
  | handP {p j n} (hl : l = 0) (hj : 1 < j) (hn : c % 2 = 1 → n = 0) (hb : c % 2 = 0 → ∃ b, n = b + 1 ∧ 32 * b % 2 ^ 32 = 0) : Acc c w l m (.alloc p) j ⟨[.hand (MoeGemmSecond.ld c)], .write (.strong .relaxed .cluster) n⟩
  | ptrPut {p j b} (hl : l = 0) (hj : 1 < j) (hb : c % 2 = 0 → 32 * b % 2 ^ 32 = 0) : Acc c w l m (.alloc p) j ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩
  | free {p v} (hl : l = 0) : Acc c w l m (.dealloc p) 2 ⟨[pairAlloc c], .rmw .weak (.dealloc (c % 2) 0 16) none v⟩
  | freeCells {p v} (hl : l = 0) : Acc c w l m (.dealloc p) 2 ⟨MoeGemmSecond.cells c, .rmw .weak (.dealloc (c % 2) 0 16) none v⟩
  | peer {p j v} (hj : 1 < j) : Acc c w l m (.dealloc p) j ⟨[pairAlloc c], .read .weak (.wait (.freed (1 - c % 2) 0 16)) v⟩

section
variable {k : KLaunch} {d : KDecoded} {c w l m : Nat} {a : Act} {r : Rec} {i j : Nat} {b : Access Loc Empty .thread}

theorem Did.acc (h : Did k d c w l m a r) (hm : (r.own[i]?).bind (·[j]?) = some (.acc b)) : Acc c w l m a i b := by
  cases h
  case arr | come | shfl | elect | wbar | tcwait =>
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .roundA | exact .roundW
  case bar => rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .barA | exact .barW
  case tcld => rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl
  case stmat vs hv =>
    rcases i with _ | _ | _ | i
    · rcases j with _ | _ | j <;> simp [met] at hm; subst hm; exact .come rfl
    · rcases j with _ | _ | j <;> simp [met] at hm; subst hm; exact .heard rfl
    · simp only [met, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hm
      obtain ⟨⟨fp, v⟩, hz, he⟩ := hm
      cases he; exact .mat (List.of_mem_zip (List.mem_of_getElem? hz)).1
    · simp [met] at hm
  case init n hn => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .init n hn
  case fence | commitG | waitRead => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm
  case wait => rcases i with _ | _ | i <;> rcases j with _ | j <;> simp at hm <;> subst hm <;> [exact .test; exact .wait]
  case arrive => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .arrive
  case load | store | mma => rcases i with _ | i <;> rcases j with _ | _ | j <;> simp at hm
  case commit => rcases i with _ | i <;> rcases j with _ | _ | j <;> simp at hm
  case cp us hl hu =>
    rcases i with _ | i
    · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
      cases h1; have := List.mem_of_getElem? h2; simp at this
    · simp at hm
  case ld => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .ld
  case ptr => rcases i with _ | i <;> rcases j with _ | j <;> simp at hm; subst hm; exact .ptr
  case stv vs hv =>
    rcases i with _ | i <;> simp at hm
    obtain ⟨p, v, hz, he⟩ := hm
    subst he
    exact .stv (List.mem_range.1 (List.of_mem_zip (List.mem_of_getElem? hz)).1)
  case allocLane hl =>
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, allocLast] at hm <;> subst hm <;> first | exact .come rfl | exact .heard rfl | exact .last (by omega)
  case allocEven v0 u x v y y' b blk hl hc hb hf =>
    cases blk <;> rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hm <;> subst hm
    all_goals first
      | exact .come rfl | exact .heard rfl | exact .grant hl hc hb hf | exact .cells hl hc hb (by omega) | exact .handW hl (by omega) nofun
      | exact .handP hl (by omega) (by omega) fun _ => ⟨_, rfl, hb⟩ | exact .ptrPut hl (by omega) fun _ => hb | exact .again hl (by omega) | exact .last (by omega)
  case allocOdd hl hc hy =>
    clear hy
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hm <;> subst hm
    all_goals first
      | exact .come rfl | exact .heard rfl | exact .handW hl (by omega) fun _ => hc | exact .handP hl (by omega) (fun _ => rfl) (by omega) | exact .ptrPut hl (by omega) (by omega) | exact .again hl (by omega) | exact .last (by omega)
  case dealloc blk =>
    by_cases hl : l = 0 <;> cases blk <;> rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp [met, hl] at hm <;> subst hm
    all_goals first | exact .come rfl | exact .heard rfl | exact .free hl | exact .freeCells hl | exact .peer (by omega)

theorem sm_eq (c o : Nat) : sm c o = .byte smem (some (c, none)) o := by unfold sm; rfl
theorem mem_cells {c : Nat} {l : Loc} : l ∈ cells c ↔ ∃ r < 128, ∃ q < 512, l = .cell c r q := by
  unfold cells; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, h, q, h', e⟩ => ⟨r, h, q, h', e.symm⟩, fun ⟨r, h, q, h', e⟩ => ⟨r, h, q, h', e.symm⟩⟩
theorem mem_stFps {c l : Nat} {o : Nat → Nat} {fp : Fp} (h : fp ∈ stFps c l o) : ∃ m < 4, ∃ h < 2, fp = by_ c (o (8 * m + 2 * (l % 4) + h) + 2 * (l / 4)) 2 := by
  unfold stFps at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨m, hm, h, hh, e⟩ := h; exact ⟨m, hm, h, hh, e.symm⟩

/-- A place that is no byte of shared memory and no cell is all of its access. -/
theorem Acc.word {l' : Loc} (h : Acc c w l m a i b) (hl : l' ∈ b.fp) (h1 : ∀ c o, l' ≠ sm c o) (h2 : ∀ c r q, l' ≠ .cell c r q) : b.fp = [l'] := by
  have nb {c o n : Nat} (h : l' ∈ by_ c o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact h1 _ _ h
  have nc {c : Nat} (h : l' ∈ MoeGemmSecond.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; exact h2 _ _ _ h
  cases h
  case mat hf => obtain ⟨_, _, _, _, e⟩ := mem_stFps hf; subst e; exact (nb hl).elim
  case cells => exact ((List.mem_append.1 hl).elim nc nc).elim
  case freeCells => exact (nc hl).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  all_goals rw [List.mem_singleton.1 hl]

/-- What is done at a round's word. -/
theorem Acc.at_round {L n : Nat} (h : Acc c w l m a i b) (hl : b.fp = [.cround L n]) : L = MoeGemmSecond.ld c ∧ i = 2 ∧
    ((∃ o p v, a = .clu (some o) p n ∧ b.op = .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v) ∨ ∃ p v, a = .clu none p n ∧ b.op = .read (.strong .acquire .cluster) (.wait (.reached 512)) v) := by
  have nb {c o n' : Nat} (h : by_ c o n' = [.cround L n]) : False := by
    obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.cround L n ∈ by_ c o n' by rw [h]; exact List.mem_singleton_self _)
    rw [sm_eq] at h; cases h
  have nc {c : Nat} (h : Loc.cround L n ∈ MoeGemmSecond.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
  cases h
  case roundA => cases hl; exact ⟨rfl, rfl, .inl ⟨_, _, _, rfl, rfl⟩⟩
  case roundW => cases hl; exact ⟨rfl, rfl, .inr ⟨_, _, rfl, rfl⟩⟩
  case mat hf => obtain ⟨_, _, _, _, e⟩ := mem_stFps hf; subst e; exact (nb hl).elim
  case cells => exact ((List.mem_append.1 (show Loc.cround L n ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim nc nc).elim
  case freeCells => exact (nc (show Loc.cround L n ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  all_goals cases hl

theorem Acc.come_str {c' w' m' : Nat} {s : Strength (Rd × Wr)} {v : Val} (h : Acc c w l m a i ⟨[.meet c' w' full m'], .rmw s .rendezvousArrive none v⟩) : s = if a.ord then .strong (.relaxed, .release) .cta else .weak := by
  generalize hb : (⟨[.meet c' w' full m'], .rmw s .rendezvousArrive none v⟩ : Access Loc Empty .thread) = b at h
  cases h <;> simp only [Access.mk.injEq, Op.rmw.injEq, reduceCtorEq, false_and, and_false] at hb
  case come => exact hb.2.1
  case again => exact hb.2.1
  case roundA => cases hb.1

/-- What is done at a meeting's word. -/
theorem Acc.at_meet {c' w' m' : Nat} (h : Acc c w l m a i b) (hl : b.fp = [.meet c' w' full m']) : a.site.isSome ∧ c' = c ∧ w' = w ∧ m' = m := by
  have nb {c o n : Nat} (h : by_ c o n = [.meet c' w' full m']) : False := by
    obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.meet c' w' full m' ∈ by_ c o n by rw [h]; exact List.mem_singleton_self _)
    rw [sm_eq] at h; cases h
  have nc {c : Nat} (h : Loc.meet c' w' full m' ∈ MoeGemmSecond.cells c) : False := by obtain ⟨_, _, _, _, h⟩ := mem_cells.1 h; cases h
  cases h
  case come h | heard h => cases hl; exact ⟨h, rfl, rfl, rfl⟩
  case again | last => cases hl; exact ⟨rfl, rfl, rfl, rfl⟩
  case mat hf => obtain ⟨_, _, _, _, e⟩ := mem_stFps hf; subst e; exact (nb hl).elim
  case cells => exact ((List.mem_append.1 (show Loc.meet c' w' full m' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim nc nc).elim
  case freeCells => exact (nc (show Loc.meet c' w' full m' ∈ _ by simp only at hl; rw [hl]; exact List.mem_singleton_self _)).elim
  case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact (nb hl).elim
  all_goals cases hl
end

/-- The accesses that an action's asynchronous work makes: number `j` of unit `u`. -/
inductive UAcc (c l : Nat) : Act → Nat → Nat → Access Loc Nat .unit → Prop
  | tcld {p A j q v} (hq : q ∈ ldCells c l A) : UAcc c l (.tcld p A) 0 j ⟨[q], .read .weak (.feed .tmem) v⟩
  | loadS {f n o c' o' v s} (hs : s ≠ [] ∧ ∀ l ∈ s, Given k d l) : UAcc c l (.load n o c' o' f) 0 0 ⟨s, .read .weak (.feed .src) v⟩
  | loadW {f n o c' o' g} (hg : ∀ l, l ∈ g ↔ l ∈ by_ c o n) : UAcc c l (.load n o c' o' f) 0 1 ⟨g, .copy 0⟩
  | loadE {f n o c' o' v} : UAcc c l (.load n o c' o' f) 0 2 (.signal (mb c' o') (.mb 0 (-(n : Nat))) v)
  | storeS {o x y v s} (hs : ∀ l, l ∈ s ↔ l ∈ by_ c o 2048) : UAcc c l (.store o x y) 0 0 ⟨s, .read .weak (.feed .src) v⟩
  | storeW {o x y g} (hg : ∀ l, l ∈ g ↔ OutBox k x y l) : UAcc c l (.store o x y) 0 1 ⟨g, .copy 0⟩
  | cpS {o col h q v s} (hh : h < 2) (hq : q < 4) (hn : s ≠ []) (hs : ∀ l ∈ s, l ∈ by_ (MoeGemmSecond.ld c + h) o 512) : UAcc c l (.cp o col) (4 * h + q) 0 ⟨s, .read .weak (.feed .src) v⟩
  | cpW {o col h q} (hh : h < 2) (hq : q < 4) : UAcc c l (.cp o col) (4 * h + q) 1 ⟨(List.range 32).flatMap fun r => (List.range 4).map fun j => .cell (MoeGemmSecond.ld c + h) (32 * q + r) (col + j), .copy 0⟩
  | mma {s A acc q0 h U j b} (hh : h < 2) (hU : MmaUnit (MoeGemmSecond.ld c) (MoeGemmSecond.ld c + h) s A acc U) (hj : U[j]? = some b) : UAcc c l (.mma s A acc q0) h j b
  | commit {o h v} (hh : h < 2) : UAcc c l (.commit o) h 0 (.signal (mb (MoeGemmSecond.ld c + h) o) (.mb 1 0) v)

section
variable {k : KLaunch} {d : KDecoded} {c w l m : Nat} {a : Act} {r : Rec} {u j : Nat} {b : Access Loc Nat .unit}

theorem Did.uacc (h : Did k d c w l m a r) (hm : (r.unit[u]?).bind (·[j]?) = some b) : UAcc k d c l a u j b := by
  cases h
  case tcld vs hv =>
    rcases u with _ | u
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hm
      obtain ⟨⟨q, v⟩, hz, rfl⟩ := hm
      exact .tcld (List.of_mem_zip (List.mem_of_getElem? hz)).1
    · simp at hm
  case load v u' s g hs hg hf => rcases u with _ | u <;> rcases j with _ | _ | _ | j <;> simp at hm <;> subst hm <;> [exact .loadS hs; exact .loadW hg; exact .loadE]
  case store hs hg hf hn => rcases u with _ | u <;> rcases j with _ | _ | j <;> simp at hm <;> subst hm <;> [exact .storeS hs; exact .storeW hg]
  case commit => rcases u with _ | _ | u <;> rcases j with _ | j <;> simp at hm <;> subst hm <;> [exact .commit (h := 0) (by decide); exact .commit (h := 1) (by decide)]
  case mma h0 h1 hv0 hv1 => rcases u with _ | _ | u <;> simp at hm <;> [exact .mma (h := 0) (by decide) h0 hm; exact .mma (h := 1) (by decide) h1 hm]
  case cp o col us hl hu =>
    obtain ⟨U, hU, hb⟩ := Option.bind_eq_some_iff.1 hm
    have hlt : u < 8 := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hU).1
    obtain ⟨v, s, h1, h2, h3, -⟩ := hu (u / 4) (by omega) (u % 4) (by omega)
    rw [show 4 * (u / 4) + u % 4 = u by omega] at h1
    simp only at hU
    rw [h1] at hU; cases hU
    have e : u = 4 * (u / 4) + u % 4 := by omega
    rcases j with _ | _ | j <;> simp [cpUnit] at hb <;> subst hb
    · have := UAcc.cpS (k := k) (d := d) (c := c) (l := l) (o := o) (col := col) (h := u / 4) (q := u % 4) (v := v) (by omega) (by omega) h2 h3
      rwa [← e] at this
    · have := UAcc.cpW (k := k) (d := d) (c := c) (l := l) (o := o) (col := col) (h := u / 4) (q := u % 4) (by omega) (by omega)
      rwa [← e] at this
  all_goals simp at hm

theorem Given.heap {l' : Loc} (h : Given k d l') : ∃ i o, l' = .heap i o := h.1
theorem OutBox.heap {x y : Nat} {l' : Loc} (h : OutBox k x y l') : ∃ i o, l' = .heap i o := by
  obtain ⟨_, _, _, _, h⟩ := h; obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact ⟨_, _, h⟩

/-- An asynchronous access is of shared memory, of cells, or of global memory. -/
theorem UAcc.place {l' : Loc} (h : UAcc k d c l a u j b) (hl : l' ∈ b.fp) : (∃ c' o, l' = sm c' o) ∨ (∃ c' r q, l' = .cell c' r q) ∨ ∃ i o, l' = .heap i o := by
  have by1 {c o n : Nat} (h : l' ∈ by_ c o n) : ∃ c' o, l' = sm c' o := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact ⟨_, _, h⟩
  cases h with
  | tcld hq => rw [List.mem_singleton.1 hl]; unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; exact .inr (.inl ⟨_, _, _, rfl⟩)
  | loadS hs => exact .inr (.inr (hs.2 _ hl).heap)
  | loadW hg => exact .inl (by1 ((hg _).1 hl))
  | loadE | commit => exact .inl (by1 hl)
  | storeS hs => exact .inl (by1 ((hs _).1 hl))
  | storeW hg => exact .inr (.inr ((hg _).1 hl).heap)
  | cpS _ _ _ hs => exact .inl (by1 (hs _ hl))
  | cpW => simp only [List.mem_flatMap, List.mem_map] at hl; obtain ⟨_, -, _, -, rfl⟩ := hl; exact .inr (.inl ⟨_, _, _, rfl⟩)
  | mma hh hU hj =>
    obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
    have cell (h : l' ∈ ds) : ∃ c' r q, l' = Loc.cell c' r q := by obtain ⟨r, -, q, -, h⟩ := (hds _).1 h; exact ⟨_, _, _, h⟩
    rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
    · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
      rcases h with ⟨-, _, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
      · obtain ⟨o, h, -⟩ := h _ hl; exact .inl ⟨_, _, h⟩
      · exact .inr (.inl (cell ((h _).1 hl)))
      · right; left
        rcases h with h | h <;> rw [h] at hl
        · unfold scaleA at hl; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, _, _, rfl⟩
        · unfold scaleB at hl; simp only [List.mem_flatMap, List.mem_map] at hl; obtain ⟨_, -, _, -, rfl⟩ := hl; exact ⟨_, _, _, rfl⟩
    · obtain rfl := List.mem_singleton.1 hj; exact .inr (.inl (cell hl))
end
end Lachesis.MoeGemmSecond
