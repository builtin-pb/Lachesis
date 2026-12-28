import Kernels.GemmListener.TmemLists
import Kernels.GemmListener.TmemFar

/-! # What touches the cells, the allocators, the byte that hands an address on, and the address -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-! ## A block and its mate -/

/-- The first block of a block's pair, and the other block. -/
def fst (k : KLaunch) (c : Nat) : Nat := bl k c (lead (rk k c))
def oth (k : KLaunch) (c : Nat) : Nat := bl k c (mate (rk k c))
theorem pool_fst {k : KLaunch} {c : Nat} : pool k c = .alloc (fst k c) 2 := rfl

section
variable (h : Setup k d) {c c' : Nat} (hc : c < k.nctas)
include h hc

theorem fst_lt : fst k c < k.nctas := h.bl_lt hc (by have := h.rk_lt c; unfold lead; omega)
theorem oth_lt : oth k c < k.nctas := h.bl_lt hc (by have := h.rk_lt c; unfold mate; split <;> omega)
theorem rk_fst : rk k (fst k c) = lead (rk k c) := h.rk_bl hc (by have := h.rk_lt c; unfold lead; omega)
theorem rk_oth : rk k (oth k c) = mate (rk k c) := h.rk_bl hc (by have := h.rk_lt c; unfold mate; split <;> omega)
theorem bl_fst {r : Nat} (hr : r < 4) : bl k (fst k c) r = bl k c r := h.bl_bl hc (by have := h.rk_lt c; unfold lead; omega) hr
theorem bl_oth {r : Nat} (hr : r < 4) : bl k (oth k c) r = bl k c r := h.bl_bl hc (by have := h.rk_lt c; unfold mate; split <;> omega) hr
theorem fst_even (e : rk k c % 2 = 0) : fst k c = c := by unfold fst lead; rw [e, Nat.sub_zero]; exact h.bl_rk hc
theorem oth_oth : oth k (oth k c) = c := by
  have hr := h.rk_lt c
  have e : mate (mate (rk k c)) = rk k c := by unfold mate; split <;> split <;> omega
  rw [oth, rk_oth h hc, e, bl_oth h hc hr]; exact h.bl_rk hc
theorem fst_oth : fst k (oth k c) = fst k c := by
  have hr := h.rk_lt c
  have e : lead (mate (rk k c)) = lead (rk k c) := by unfold mate lead; split <;> omega
  rw [fst, rk_oth h hc, e, bl_oth h hc (by unfold lead; omega)]; rfl
theorem fst_fst : fst k (fst k c) = fst k c := fst_even h (fst_lt h hc) (by rw [rk_fst h hc]; unfold lead; omega)
theorem even_fst : rk k (fst k c) % 2 = 0 := by rw [rk_fst h hc]; unfold lead; omega
theorem oth_even (e : rk k c % 2 = 0) : oth k c = bl k c (rk k c + 1) := by unfold oth mate; rw [ite_eq_left e]
theorem oth_odd (e : rk k c % 2 = 1) : oth k c = fst k c := by unfold oth fst mate lead; rw [ite_eq_right (by omega), e]
theorem oth_parity : rk k (oth k c) % 2 = 1 - rk k c % 2 := by rw [rk_oth h hc]; unfold mate; split <;> omega
end

/-! ## The accesses of a thread -/

/-- The places at hand. -/
def Tmz (z : Loc) : Prop := (∃ c r q, z = .cell c r q) ∨ (∃ c n, z = .alloc c n) ∨ (∃ c, z = .hand c) ∨ ∃ c p, z = sm c p ∧ 384 ≤ p ∧ p < 512

/-- What action `a` of lane `l` in block `c` does itself to one of them, in stage `j` of its record. -/
inductive TAcc (k : KLaunch) (c l : Nat) : Act → Nat → Access Loc Empty .thread → Prop
  | room {b v} (h0 : l = 0) (hc : rk k c % 2 = 0) (hf : (Cond.room 16).eval v = some true → v.fits b 16) : TAcc k c l .alloc 2 ⟨[pool k c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
  | cells {b v} (h0 : l = 0) (hc : rk k c % 2 = 0) : TAcc k c l .alloc 3 ⟨cells c ++ cells (bl k c (rk k c + 1)), .rmw .weak (.alloc b 16) none v⟩
  | handE {j v} (h0 : l = 0) (hc : rk k c % 2 = 0) (hj : j = 4 ∨ j = 7) : TAcc k c l .alloc j ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩
  | handP {b} (h0 : l = 0) (hc : rk k c % 2 = 0) : TAcc k c l .alloc 5 ⟨[.hand c], .write (.strong .relaxed .cluster) (b + 1)⟩
  | ptrE {b} (h0 : l = 0) (hc : rk k c % 2 = 0) : TAcc k c l .alloc 6 ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩
  | handN {v} (h0 : l = 0) (hc : rk k c % 2 = 1) : TAcc k c l .alloc 2 ⟨[.hand (bl k c (rk k c - 1))], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩
  | ptrO {b} (h0 : l = 0) (hc : rk k c % 2 = 1) : TAcc k c l .alloc 3 ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩
  | handZ (h0 : l = 0) (hc : rk k c % 2 = 1) : TAcc k c l .alloc 4 ⟨[.hand (bl k c (rk k c - 1))], .write (.strong .relaxed .cluster) 0⟩
  | relinquish {v} (h0 : l = 0) : TAcc k c l .relinquish 2 ⟨[pool k c], .rmw .weak (.relinquish (rk k c % 2)) none v⟩
  | left {j v} : TAcc k c l .relinquish j ⟨[pool k c], .read .weak (.wait (.relinquished (1 - rk k c % 2))) v⟩
  | free {v} (h0 : l = 0) : TAcc k c l .dealloc 2 ⟨[pool k c], .rmw .weak (.dealloc (rk k c % 2) 0 16) none v⟩
  | freeCells {v} (h0 : l = 0) : TAcc k c l .dealloc 2 ⟨GemmListener.cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none v⟩
  | freed {j v} : TAcc k c l .dealloc j ⟨[pool k c], .read .weak (.wait (.freed (1 - rk k c % 2) 0 16)) v⟩
  | ptr {v} : TAcc k c l .ptr 0 ⟨by_ c ptrAt 4, .read .weak .ret v⟩

theorem Tmz.by_ {z : Loc} {c o n : Nat} (hz : Tmz z) (h : z ∈ by_ c o n) : ∃ p, z = sm c p ∧ 384 ≤ p ∧ p < 512 ∧ o ≤ p ∧ p < o + n := by
  obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h
  rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨c', p', h, h3, h4⟩ <;> (try unfold sm at h)
  · cases h
  · cases h
  · cases h
  · cases h; exact ⟨p, rfl, h3, h4, h1, h2⟩
theorem Tmz.not_by {z : Loc} {c o n : Nat} (hz : Tmz z) (ho : o + n ≤ 384 ∨ 512 ≤ o) (h : z ∈ GemmListener.by_ c o n) : False := by obtain ⟨p, h⟩ := hz.by_ h; omega
theorem Tmz.not_meet {z : Loc} {c w m : Nat} (hz : Tmz z) (h : z = .meet c w full m) : False := by
  subst h; rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (try unfold sm at h) <;> cases h
theorem Tmz.not_cround {z : Loc} {c m : Nat} (hz : Tmz z) (h : z = .cround c m) : False := by
  subst h; rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (try unfold sm at h) <;> cases h
theorem Tmz.not_bar {z : Loc} {c : Nat} {i : Fin 16} (hz : Tmz z) (h : z = .bar c i) : False := by
  subst h; rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (try unfold sm at h) <;> cases h
theorem Tmz.not_heap {z : Loc} {i o : Nat} (hz : Tmz z) (h : z = .heap i o) : False := by
  subst h; rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (try unfold sm at h) <;> cases h
theorem Tmz.not_par {z : Loc} {n : String} {j : Nat} (hz : Tmz z) (h : z = .byte n none j) : False := by
  subst h; rcases hz with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (try unfold sm at h) <;> cases h

section
variable {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} {j n : Nat} {b : Access Loc Empty .thread} {z : Loc}

/-- What a thread does itself to one of the places at hand. -/
theorem Did.tm (h : Did k d c w l p m a q r m' q') (h0 : q.ptr = 0) (hf : a.clear) (hj : (r.own[j]?).bind (·[n]?) = some (.acc b)) (hl : z ∈ b.fp) (hz : Tmz z) : TAcc k c l a j b := by
  have meet {site arg j : Nat} {ord : Bool} {told : Told} {rest : List (List (Ev Loc))} (h : ((met c w m site arg ord told ++ rest)[j]?).bind (·[n]?) = some (.acc b)) : ∃ j', j = j' + 2 ∧ (rest[j']?).bind (·[n]?) = some (.acc b) := by
    rcases j with _ | _ | j
    · rcases n with _ | _ | n <;> simp [met] at h; subst h; exact (hz.not_meet (List.mem_singleton.1 hl)).elim
    · rcases n with _ | n <;> simp [met] at h; subst h; exact (hz.not_meet (List.mem_singleton.1 hl)).elim
    · exact ⟨j, rfl, h⟩
  have meet' {site arg j : Nat} {ord : Bool} {told : Told} (h : ((met c w m site arg ord told)[j]?).bind (·[n]?) = some (.acc b)) : False := by
    obtain ⟨j', -, h⟩ := meet (rest := []) (by rw [List.append_nil]; exact h); simp at h
  have far {c' o n : Nat} (ho : o + n ≤ 384 ∨ 512 ≤ o) (h : z ∈ by_ c' o n) : TAcc k c l a j b := (hz.not_by ho h).elim
  cases h
  case arr => obtain ⟨_ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp at h; subst h; exact (hz.not_cround (List.mem_singleton.1 hl)).elim
  case come => obtain ⟨_ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp at h; subst h; exact (hz.not_cround (List.mem_singleton.1 hl)).elim
  case shfl | elect | wbar => exact (meet' hj).elim
  case barArr => obtain ⟨_ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp at h; subst h; exact (hz.not_bar (List.mem_singleton.1 hl)).elim
  case barSync => obtain ⟨_ | _ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp at h <;> subst h <;> exact (hz.not_bar (List.mem_singleton.1 hl)).elim
  case tcld =>
    rcases j with _ | j
    · rcases n with _ | n <;> simp at hj
    · rw [List.getElem?_cons_succ] at hj; exact (meet' hj).elim
  case tcwait => obtain ⟨_ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp at h
  case allocLane => obtain ⟨_ | j, rfl, h⟩ := meet hj <;> rcases n with _ | n <;> simp [allocLast] at h; subst h; exact (hz.not_meet (List.mem_singleton.1 hl)).elim
  case allocEven blk hl0 hc hb hr =>
    obtain ⟨j, rfl, h⟩ := meet hj
    cases blk
    · rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | n <;> simp [handWait, handPut, ptrPut, allocAgain, allocLast] at h <;> subst h
      · exact .room hl0 hc hr
      · exact .cells hl0 hc
      · exact .handE hl0 hc (.inl rfl)
      · exact .handP hl0 hc
      · exact .ptrE hl0 hc
      · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
      · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
    · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | n <;> simp [handWait, handPut, ptrPut, allocAgain, allocLast] at h <;> subst h
      · exact .room hl0 hc hr
      · exact .cells hl0 hc
      · exact .handE hl0 hc (.inl rfl)
      · exact .handP hl0 hc
      · exact .ptrE hl0 hc
      · exact .handE hl0 hc (.inr rfl)
      · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
      · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
  case allocOdd hl0 hc hb =>
    obtain ⟨j, rfl, h⟩ := meet hj
    rcases j with _ | _ | _ | _ | _ | j <;> rcases n with _ | n <;> simp only [handWait, handPut, ptrPut, allocAgain, allocLast, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, Option.some.injEq, Ev.acc.injEq, reduceCtorEq, List.length_nil, List.length_cons] at h <;> try subst h
    · exact .handN hl0 hc
    · exact .ptrO hl0 hc
    · exact .handZ hl0 hc
    · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
    · exact (hz.not_meet (List.mem_singleton.1 hl)).elim
  case relinquish blk =>
    obtain ⟨j, rfl, h⟩ := meet hj
    by_cases hl0 : l = 0 <;> cases blk <;> rcases j with _ | _ | j <;> rcases n with _ | n <;> simp [hl0] at h <;> subst h <;> first | exact .relinquish hl0 | exact .left
  case dealloc blk _ =>
    obtain ⟨j, rfl, h⟩ := meet hj
    by_cases hl0 : l = 0 <;> cases blk <;> rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp [hl0] at h <;> subst h <;> first | exact .free hl0 | exact .freeCells hl0 | exact .freed
  case bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hj
  case badLd => rcases j with _ | _ | _ | j <;> rcases n with _ | n <;> simp at hj
  case loose => exact absurd h0 ‹_›
  case init => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; exact far (.inl hf) hl
  case fence | commitG | waitRead => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj
  case wait | query => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hj <;> subst hj <;> exact far (.inl hf) hl
  case arrive => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; exact far (.inl hf) hl
  case ask | load | mma | commit => rcases j with _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hj; simpa using List.mem_of_getElem? hj
  case store => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj
  case answer => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; exact far (.inl (by have : _ < 2 := hf; unfold respAt; omega)) hl
  case ptr => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; exact .ptr
  case row hf' _ _ => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; obtain ⟨⟨_, _, h⟩, -⟩ := hf'.2 _ hl; exact (hz.not_heap h).elim
  case colOne hf' _ _ => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; obtain ⟨⟨_, _, h⟩, -⟩ := hf'.2 _ hl; exact (hz.not_heap h).elim
  case stage => rcases j with _ | j <;> rcases n with _ | n <;> simp at hj; subst hj; exact far (.inr (by unfold scaleAt; omega)) hl
  case cols =>
    rcases j with _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hj
    obtain ⟨⟨_, _⟩, -, h⟩ := List.mem_map.1 (List.mem_of_getElem? hj)
    cases h; exact far (.inr (by unfold scaleAt; omega)) hl
  case put =>
    rcases j with _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hj
    obtain ⟨⟨_, _⟩, -, h⟩ := List.mem_map.1 (List.mem_of_getElem? hj)
    cases h; exact far (.inr (by have : 512 ≤ _ := hf; omega)) hl

/-- What the units of an action do to them: `u` is the unit's number, `c'` its issue. -/
inductive UTm (k : KLaunch) (c l : Nat) : Act → Nat → AsyncOp → Access Loc Nat .unit → Prop
  | tcld {a j v} (hj : j < 32) : UTm k c l (.tcld a) 0 .tcLd ⟨[.cell c (a / 2 ^ 16 + l) (a % 2 ^ 16 + j)], .read .weak (.feed .tmem) v⟩
  | write {s a acc q u n} (hu : u < 2) : UTm k c l (.mma s a acc q) u (.mma (128 * a) (256, 128)) ⟨accFp (bl k c (lead (rk k c) + u)) a, .write .weak n⟩
  | add {s a q u v} (hu : u < 2) : UTm k c l (.mma s a true q) u (.mma (128 * a) (256, 128)) ⟨accFp (bl k c (lead (rk k c) + u)) a, .read .weak (.feed .acc) v⟩

theorem Did.utm {u : Nat} {c' : AsyncOp} {b0 : Access Loc Nat .unit} (h : Did k d c w l p m a q r m' q') (h0 : q.ptr = 0) (hf : a.clear) (hc : (r.own[0]?).bind (·[u]?) = some (.issue c')) (hu : (r.unit[u]?).bind (·[n]?) = some b0) (hl : z ∈ b0.fp) (hz : Tmz z) : UTm k c l a u c' b0 := by
  have ld {a : Nat} {vs : List Val} (hc : ([Ev.issue AsyncOp.tcLd] : List (Ev Loc))[u]? = some (.issue c')) (hu : (([((ldCells c l a).zip vs).map fun (x, v) => (⟨[x], .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit)] : List _)[u]?).bind (·[n]?) = some b0) : UTm k c l (.tcld a) u c' b0 := by
    rcases u with _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq, Option.some.injEq, Ev.issue.injEq] at hc hu
    subst hc
    obtain ⟨⟨z', v⟩, h1, h2⟩ := List.mem_map.1 (List.mem_of_getElem? hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.of_mem_zip h1).1
    cases h2; exact .tcld (List.mem_range.1 hj)
  have ma {s a' q0 : Nat} {acc : Bool} {u0 u1 : List (Access Loc Nat .unit)} (hv0 : MmaSum (bl k c (lead (rk k c))) 0 (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a' acc q0 u0)
      (hv1 : MmaSum (bl k c (lead (rk k c) + 1)) 1 (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a' acc q0 u1)
      (hc : ([Ev.issue (.mma (128 * a') (256, 128)), .issue (.mma (128 * a') (256, 128))] : List (Ev Loc))[u]? = some (.issue c')) (hu : (([u0, u1] : List _)[u]?).bind (·[n]?) = some b0) : UTm k c l (.mma s a' acc q0) u c' b0 := by
    have one {h : Nat} {U : List (Access Loc Nat .unit)} (h1 : h < 2) (hv : MmaSum (bl k c (lead (rk k c) + h)) h (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a' acc q0 U) (hU : U[n]? = some b0) : UTm k c l (.mma s a' acc q0) h (.mma (128 * a') (256, 128)) b0 := by
      obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := hv
      rcases List.mem_append.1 (List.mem_of_getElem? hU) with hU | hU
      · obtain ⟨⟨⟨fp, o⟩, v⟩, h2, rfl⟩ := List.mem_map.1 hU
        have h2 := (List.of_mem_zip h2).1
        simp only [readList, List.mem_cons, List.mem_append, List.mem_ite_nil_right, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        rcases h2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩
        · exact (hz.not_by (.inr (by unfold rowsAt; omega)) (hA _ hl)).elim
        · exact (hz.not_by (.inr (by unfold colsAt; omega)) (hB0 _ hl)).elim
        · exact (hz.not_by (.inr (by unfold colsAt; omega)) (hB1 _ hl)).elim
        · exact .add h1
      · obtain rfl := List.mem_singleton.1 hU; exact .write h1
    rcases u with _ | _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq, Option.some.injEq, Ev.issue.injEq] at hc hu <;> subst hc
    · exact one (by decide) hv0 hu
    · exact one (by decide) hv1 hu
  cases h
  case tcld => exact ld (by simpa using hc) hu
  case badLd => exact ld (by simpa using hc) hu
  case mma hv0 hv1 _ => exact ma hv0 hv1 (by simpa using hc) hu
  case loose => exact absurd h0 ‹_›
  case ask =>
    obtain ⟨U, hU, hn⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hU)
    have : _ < 2 := hf
    have := List.mem_of_getElem? hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact (hz.not_by (.inl (by unfold respAt; omega)) hl).elim
    · exact (hz.not_by (.inl (by unfold ansAt; omega)) hl).elim
  case load us hl' hu' =>
    obtain ⟨U, hU, hn⟩ := Option.bind_eq_some_iff.1 hu
    have hlt := (List.getElem?_eq_some_iff.1 hU).1
    obtain ⟨U', h1, s, g, f, v, u', rfl, h2, h3, -⟩ := hu' u _ (List.getElem?_eq_getElem (hl' ▸ hlt))
    simp only at hU; rw [hU] at h1; cases h1
    have hf : 33792 ≤ _ ∧ _ ≤ 384 := hf
    have := List.mem_of_getElem? hn
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (rfl | rfl | rfl) | h
    · obtain ⟨⟨_, _, h⟩, -⟩ := h2 _ hl; exact (hz.not_heap h).elim
    · exact (hz.not_by (.inr (by omega)) ((h3 _).1 (.inl hl))).elim
    · exact (hz.not_by (.inl (by omega)) hl).elim
    · split at h
      · cases h
      · obtain rfl := List.mem_singleton.1 h
        exact (hz.not_by (.inr (by omega)) ((h3 _).1 (.inr hl))).elim
  case store hU =>
    obtain ⟨s, g, v, rfl, -, h1, h2⟩ := hU.bytes
    rcases u with _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hu
    have := List.mem_of_getElem? hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact (hz.not_by (.inr (by unfold bufAt; omega)) (h1 _ hl)).elim
    · obtain ⟨_, -, _, -, _, -, h⟩ := h2 _ hl
      unfold Arr.at at h
      split at h
      · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact (hz.not_heap h).elim
      · cases h
  case commit =>
    obtain ⟨U, hU, hn⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨⟨r', i⟩, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hU)
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hn)
    exact (hz.not_by (.inl hf) hl).elim
  all_goals simp at hu
end

/-! ## The accesses of an execution -/

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j n : Nat} {x : Entry} {y : Ev Loc} {e i0 : E} {r : Rec} {z : Loc}

/-- What a thread does itself to one of the places at hand. -/
theorem own_tm (R : W.Right) {q : Thread k × Nat} (he : W.H.ev e = .own t q j y) (hl : W.H.In e z) (hz : Tmz z) : ∃ i x b, W.Do t i x j (.acc b) e ∧ TAcc k t.1 (ln t) x.act j b ∧ z ∈ b.fp := by
  have hl : z ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
  obtain ⟨i, rc, n, rfl, hr, hn, ⟨h1, -, h⟩ | ⟨x, h⟩ | ⟨x, -, -, -, h⟩⟩ := R.own he
  · exfalso
    rcases h with h | ⟨st, h, hq⟩
    · simp [h] at hn
    · rw [h] at hn
      rcases j with _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hn
      have hq := hq _ (List.mem_of_getElem? hn)
      unfold QuietEv at hq
      split at hq
      · rcases hq.2 with h | h
        · obtain ⟨_, h⟩ := h _ hl; exact hz.not_par h
        · obtain ⟨⟨_, _, h⟩, -⟩ := h _ hl; exact hz.not_heap h
      · cases hl
      · exact hq
  · have D : W.Do t i x j y e := ⟨h.tag, he⟩
    obtain ⟨_, hd⟩ := h.did
    cases y with
    | acc b => exact ⟨i, x, b, D, hd.tm h.ptr (far_at (R.mem D).1) hn hl hz, hl⟩
    | meet z' o ins =>
      exfalso
      obtain rfl := List.mem_singleton.1 hl
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
      exact hz.not_meet (hd.meets h.ptr (Option.bind_eq_some_iff.2 ⟨_, h1, h2⟩))
    | _ => cases hl
  · exfalso
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hz.not_meet (List.mem_singleton.1 hl)

/-- What is done to one of the places at hand. -/
theorem touch (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e z) (hz : Tmz z) : (∃ t i x j b, W.Do t i x j (.acc b) e ∧ TAcc k t.1 (ln t) x.act j b ∧ z ∈ b.fp) ∨ ∃ t i x r n c b0 i0 b, W.Unit t i x r n c b0 i0 e b ∧ UTm k t.1 (ln t) x.act n c b0 ∧ z ∈ b0.fp := by
  cases hev : W.H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 j y => obtain ⟨i, x, b, h⟩ := own_tm R hev hl hz; exact .inl ⟨t, i, x, j, b, h⟩
  | unit i0 b =>
    obtain ⟨t, i, x, r, n, c, b0, U⟩ := unit_ R hev
    have hl : z ∈ b0.fp := by rw [← U.fp]; simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨m, hm⟩ := U.unit
    obtain ⟨_, hd⟩ := U.rcd.did
    exact .inr ⟨t, i, x, r, n, c, b0, i0, b, U, hd.utm U.rcd.ptr (far_at (R.mem U.doo).1) U.own hm hl hz, hl⟩
end World
end Lachesis.GemmListener
