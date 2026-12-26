import Kernels.MegaMoe.TileV
import Kernels.MegaMoe.SValid

/-! # Who writes in the device's memory

A line writes there at an operand of `gtaps`; a copy, in the rooms of its map. What is written is always a number: no barrier stands there. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

/-- What an access to the device's memory does. -/
def Plain (o : Op Empty .thread) : Prop := o.writes = false ∨ (∃ sm n, o = .write sm n) ∨ ∃ sm a xs w bk v, o = .rmw sm (.atom a xs w) bk v

/-- Lines that write there. -/
def gwr : Instr Nat → Bool
  | .st _ (.sp .global) .. | .atom _ (.sp .global) .. | .red _ (.sp .global) .. => true
  | _ => false

theorem arr_none : ((List.range len).all fun p => match (line p).2 with | .arrive _ (.sp .global) .. => false | _ => true) = true := by decide +kernel

theorem locGl (h : Setup k d C) {al v : Nat} {l : Loc} : (env k d t).locate (.sp .global) al v = some l ↔ k.allocLoc al v = some l := by rw [h.global]

theorem shared_heap (h : Setup k d C) {al v a x : Nat} : (env k d t).locate (.sp .shared) al v ≠ some (.heap a x) := fun hl => by
  obtain ⟨o, -, -, h1⟩ := h.own_inv t hl; rw [sm_def] at h1; cases h1
theorem pair_heap (h : Setup k d C) {al v a x : Nat} : (env k d t).locate .cluster al v ≠ some (.heap a x) := fun hl => by
  obtain ⟨c, o, -, -, -, -, h1⟩ := h.both_inv t hl; rw [sm_def] at h1; cases h1
theorem param_heap {al v a x : Nat} : (env k d t).locate (.sp .param) al v ≠ some (.heap a x) := by
  intro hl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al v = _ at hl
  simp only [Vars.locateIn, Vars.locate] at hl
  obtain ⟨y, -, hx⟩ := List.exists_of_findSome?_eq_some hl
  split at hx <;> cases hx

theorem gtap_ok (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hk : special i = false) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) {a x : Nat} (hm : Loc.heap a x ∈ b.fp) :
    ∃ y ∈ gtaps i, (b.op.writes = true → gwr i = true) ∧ Plain b.op ∧ ∃ v j, s.val (env k d t) y.1 = some v ∧ j < y.2 ∧ v % y.2 = 0 ∧ k.allocLoc 1 (v + j) = some (.heap a x) := by
  have none_ : r = ⟨[], []⟩ → False := fun hr => by rw [hr] at hst; cases hst
  unfold Valid at hv
  rw [N.fetch, hl] at hv
  obtain ⟨told, pick, hv⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨gb, -, hv⟩ := hv
  cases gb with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv; exact (none_ hv.1.symm).elim
  | true =>
  simp only [↓reduceIte] at hv
  have cell : ∀ {sp : Win} {v : Nat}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k d t).locate sp 1 v = some (.heap a x) → k.allocLoc 1 v = some (.heap a x) ∧ sp = .sp .global := fun {sp v} hs h4 => by
    rcases sp with _ | sp | _
    · cases hs
    · cases sp with
      | param => exact absurd h4 param_heap
      | global => exact ⟨(locGl h).1 h4, rfl⟩
      | shared => exact absurd h4 (shared_heap h)
      | _ => cases hs
    · exact absurd h4 (pair_heap h)
  have on : ∀ {al v : Nat}, ((env k d t).locate (.sp .global) al v).isSome → v % al = 0 := fun {al v} hs => by
    rw [h.global] at hs
    by_contra hc
    unfold KLaunch.allocLoc at hs
    simp [hc] at hs
  have byt : ∀ {sp : Win} {n v : Nat} {ls : List Loc}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k d t).bytes sp n n v = some ls → Loc.heap a x ∈ ls → ∃ j < n, v % n = 0 ∧ k.allocLoc 1 (v + j) = some (.heap a x) ∧ sp = .sp .global := fun {sp n v ls} hs h1 h2 => by
    obtain ⟨j, h3, h4⟩ := mem_bytes h1 h2
    obtain ⟨h5, rfl⟩ := cell hs h4
    replace h1 := bind_iff.1 h1
    obtain ⟨_, h6, -⟩ := h1
    exact ⟨j, h3, on (guard_iff.1 h6), h5, rfl⟩
  have elm : ∀ {sp : Win} {n m v : Nat} {ls : List (List Loc)} {fp : List Loc}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k d t).elems sp n m v = some ls → fp ∈ ls → Loc.heap a x ∈ fp → ∃ j < n * m, v % (n * m) = 0 ∧ k.allocLoc 1 (v + j) = some (.heap a x) ∧ sp = .sp .global := fun {sp n m v ls fp} hs h1 h2 h3 => by
    obtain ⟨j, h3, h4⟩ := mem_elems h1 h2 h3
    obtain ⟨h5, rfl⟩ := cell hs h4
    replace h1 := bind_iff.1 h1
    obtain ⟨_, h6, -⟩ := h1
    exact ⟨j, h3, on (guard_iff.1 h6), h5, rfl⟩
  have quiet : (∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st) → False := fun h1 => h1 st hst b hb
  have meet0 : ∀ {i' : Instr Nat} {x' ord told pick rest so ok}, meetStep (env k d t) s i' x' ord told pick rest so ok = some (r, s') → (∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → Loc.heap a x ∉ b.fp) → False := fun h1 h2 => by
    rcases meet_acc h1 (.inl ⟨st, hst, b, hb, rfl, Iff.rfl⟩ : Holds r b.fp b.op.writes) with h3 | ⟨st, h3, b', h4, h5, -⟩
    · rw [h3] at hm; cases List.mem_singleton.1 hm
    · exact h2 st h3 b' h4 (h5 ▸ hm)
  cases i with
  | cpBulk | commit | alloc | stmatrix | mma | tcCp | dealloc | tcLd | prefetchMap => cases hk
  | mbInit a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    obtain ⟨j, h4, -, h5, h6⟩ := byt rfl h1 hm; cases h6
  | arrive sem sp x a n tx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    obtain ⟨j, h4, h0, h5, rfl⟩ := byt hk h1 hm
    have := List.all_eq_true.1 arr_none s.pc (List.mem_range.2 N.lt)
    rw [hl] at this; cases this
  | waitLoop o0 sc x a ph q body p pos hint =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    have : b.fp = ls := by rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> rfl
    rw [this] at hm
    obtain ⟨j, h4, -, h5, h6⟩ := byt rfl h1 hm; cases h6
  | stAsync n a xs mb =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, q, hq, _, -, ls, h1, ys, -, lm, h2, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst; simp at hb
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    obtain ⟨j, h4, h0, h5, rfl⟩ := elm hk h1 (List.fst_mem_of_mem_zipIdx h5) hm
    exact ⟨_, List.mem_singleton.2 rfl, fun h => (by cases h), .inl rfl, v, j, hv1, h4, h0, h5⟩
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    obtain ⟨j, h4, h0, h5, rfl⟩ := elm hk h1 (List.of_mem_zip h5).1 hm
    exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, .inr (.inl ⟨_, _, rfl⟩), v, j, hv1, h4, h0, h5⟩
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    obtain ⟨j, h4, h0, h5, rfl⟩ := byt hk h1 hm
    exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, .inr (.inr ⟨_, _, _, _, _, _, rfl⟩), v, j, hv1, h4, h0, h5⟩
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    obtain ⟨j, h4, h0, h5, rfl⟩ := elm hk h1 (List.fst_mem_of_mem_zipIdx h5) hm
    exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, .inr (.inr ⟨_, _, _, _, _, _, rfl⟩), v, j, hv1, h4, h0, h5⟩
  | spin sem sp n x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    have : b.fp = ls ∧ b.op.writes = false := by rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
    rw [this.1] at hm
    obtain ⟨j, h4, h0, h5, rfl⟩ := byt hk h1 hm
    exact ⟨_, List.mem_singleton.2 rfl, fun h => (by rw [this.2] at h; cases h), .inl this.2, v, j, hv1, h4, h0, h5⟩
  | trap => cases hv
  | alu | approx | unpack | policy | bra | mapa =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact (none_ (by simp_all)).elim
  | fence | groupCommit | launchDependents | asyncWait | exit =>
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    exact (quiet (by rw [← hv.1]; simp)).elim
  | barWarp => exact (meet0 (barWarp_step hv) (by simp)).elim
  | shfl | vote | redux | elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact (meet0 (by assumption) (by simp)).elim
  | tcWait => exact (meet0 hv (by simp)).elim
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨l, hl', hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    simp only [List.mem_singleton] at h1; subst h1
    simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2
    cases hl'
    cases List.mem_singleton.1 h3
  | cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    simp only [List.mem_singleton] at h1; subst h1
    simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2
    cases List.mem_singleton.1 h3
  | bar b n f =>
    cases f with
    | arrive | red => cases hk
    | sync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv
    obtain ⟨id, -, _, -, _, -, hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    have : b.fp = [Loc.bar t.1 id] := by
      simp only [barEvs] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · simp only [List.mem_singleton] at h1; subst h1
        simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; rfl
      · split at h1
        · simp only [List.mem_singleton] at h1; subst h1
          simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; rfl
        · cases h1
    rw [this] at h3
    cases List.mem_singleton.1 h3
  | _ => cases hk
end Lachesis.MegaMoe
