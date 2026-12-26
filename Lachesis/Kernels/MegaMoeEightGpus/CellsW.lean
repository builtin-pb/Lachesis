import Kernels.MegaMoeEightGpus.CellsV
import Kernels.MegaMoeEightGpus.UnitV

/-! # The cells of a load, of a product and of a copy of scales -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {N : Nat → Nat} {t u : Thread k} {i : Nat}

/-- The cells of block `c`'s accumulator of round `n`, of `m` columns. -/
def AccOf (k : Job) (c n m : Nat) (l : Loc) : Prop := ∃ x < 128, ∃ y < m, l = k.own (.cell c x (192 * (n % 2) + y))

/-- What a list of addresses names in one of the pair's blocks. -/
theorem tm_mem (h : Setup k C) {f : Loc → Option Loc} {b : Nat} (hf : ∀ x y, f (k.own (.cell t.1 x y)) = some (k.own (.cell b x y))) {as : List Nat} (ha : ∀ a ∈ as, a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512) {cs : List Loc} (hm : (as.mapM ((env k t).locate (.sp .tmem) 1)).bind (fun x => x.mapM f) = some cs) :
    ∀ l, l ∈ cs ↔ ∃ a ∈ as, l = k.own (.cell b (a / 2 ^ 16) (a % 2 ^ 16)) := by
  have e1 : as.mapM ((env k t).locate (.sp .tmem) 1) = some (as.map fun a => k.own (.cell t.1 (a / 2 ^ 16) (a % 2 ^ 16))) := mapM_all fun a h1 => Setup.cellAt t (ha a h1).1 (ha a h1).2
  rw [e1, Option.bind_some, List.mapM_map, mapM_all (f := f ∘ fun a => k.own (.cell t.1 (a / 2 ^ 16) (a % 2 ^ 16))) (g := fun a => k.own (.cell b (a / 2 ^ 16) (a % 2 ^ 16))) fun a _ => hf _ _] at hm
  cases hm
  intro l
  simp only [List.mem_map]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩

theorem mma_cells (h : Setup k C) {f : Loc → Option Loc} {b : Nat} (hf : ∀ x y, f (k.own (.cell t.1 x y)) = some (k.own (.cell b x y))) {at' va vx vb n ia ib q j : Nat} {acc : Bool} (hva : va = 192 * (q % 2)) (hn : n ≤ 192) {ds : List Loc} (hd : (env k t).mmaCells (mmaX at' va vx vb n 1 ia ib acc) f 2 j = some ds) : ∀ l, l ∈ ds ↔ AccOf k b q n l := by
  have hq : q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmem : ∀ x : Nat × Nat, x ∈ (mmaX at' va vx vb n 1 ia ib acc).cells 2 j ↔ x.1 < 128 ∧ x.2 < n := fun x => by
    unfold Mma.cells
    rw [show (mmaX at' va vx vb n 1 ia ib acc).m / 2 = 128 by change 256 / 2 = 128; decide, show (mmaX at' va vx vb n 1 ia ib acc).n = n from rfl]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨r, hr, m, ⟨hm, -⟩, rfl⟩; exact ⟨hr, hm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x.1, h1, x.2, ⟨h2, by simp [Mma.on, mmaX]⟩, rfl⟩
  unfold Env.mmaCells at hd
  rw [mapM_all (g := fun x : Nat × Nat => k.own (.cell b x.1 (va + x.2))) fun x hx => ?_] at hd
  swap
  · obtain ⟨h1, h2⟩ := (hmem x).1 hx
    obtain ⟨r, m⟩ := x
    have e2 : tmemAt (mmaX at' va vx vb n 1 ia ib acc).d ((mmaX at' va vx vb n 1 ia ib acc).dAt r m 2).1 ((mmaX at' va vx vb n 1 ia ib acc).dAt r m 2).2 = tmemAt va r m := rfl
    have e : tmemAt va r m = 2 ^ 16 * r + (va + m) := by unfold tmemAt; simp only at h1 h2; omega
    have e3 : (2 ^ 16 * r + (va + m)) / 2 ^ 16 = r := by simp only at h2; omega
    have e4 : (2 ^ 16 * r + (va + m)) % 2 ^ 16 = va + m := by simp only at h2; omega
    simp only [e2, Option.bind_eq_bind]
    rw [e, Setup.cellAt t (by rw [e3]; exact h1) (by rw [e4]; simp only at h2; omega), e3, e4, Option.bind_some, hf]
  cases hd
  intro l
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    exact ⟨x.1, h1, x.2, h2, by rw [hva]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), (hmem _).2 ⟨hx, hy⟩, by rw [hva]⟩

/-- Where the scales of a product lie: of the first matrix by its rows, of the second by its columns, for each quarter of the lanes. -/
def scA : List Nat := (List.range 128).map fun r => tmemAt 392 r (r / 32)
def scB (n : Nat) : List Nat := (List.range 4).flatMap fun p => (List.range n).map fun j => tmemAt 384 (32 * p + j % 32) (j / 32)
theorem scA_at : ∀ a ∈ scA, a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 = 392 + a / 2 ^ 16 / 32 := by decide +kernel
theorem scB_at : ∀ a ∈ scB 192, a / 2 ^ 16 < 128 ∧ 384 ≤ a % 2 ^ 16 ∧ a % 2 ^ 16 < 392 := by decide +kernel
theorem scB_sub {n : Nat} (hn : n ≤ 192) : ∀ a ∈ scB n, a ∈ scB 192 := fun a h => by
  obtain ⟨p, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨j, h3, rfl⟩ := List.mem_map.1 h2
  exact List.mem_flatMap.2 ⟨p, h1, List.mem_map.2 ⟨j, List.mem_range.2 (by have := List.mem_range.1 h3; omega), rfl⟩⟩

/-- **What one side's unit of a product reads**: shared memory; its accumulator, if it adds to it; and the scales, of both matrices. -/
theorem mma_reads (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {at' va vx vb n ia ib j : Nat} {acc : Bool} (hn : n ≤ 192) (hj : j < 2) {rs : List (List Loc × AsyncOperand)} (hr : (env k t).mmaReads (mmaX at' va vx vb n 1 ia ib acc) ss j = some rs) :
    ∃ (c : Lachesis.Side Loc) (A B : List Loc), ss[j]? = some c ∧ (∀ x y, c.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + j) x y))) ∧ (A, .tmem) ∈ rs ∧ (B, .tmem) ∈ rs ∧ (∀ l, l ∈ A ↔ ∃ a ∈ scA, l = k.own (.cell (ld t.1 + j) (a / 2 ^ 16) (a % 2 ^ 16))) ∧ (∀ l, l ∈ B ↔ ∃ a ∈ scB n, l = k.own (.cell (ld t.1 + j) (a / 2 ^ 16) (a % 2 ^ 16))) ∧
      ∀ p ∈ rs, (∀ l ∈ p.1, NoCell k l) ∨ p = (A, .tmem) ∨ p = (B, .tmem) ∨ acc = true ∧ p.2 = .acc ∧ (env k t).mmaCells (mmaX at' va vx vb n 1 ia ib acc) c.tm 2 j = some p.1 := by
  obtain ⟨c0, c1, hs2, s0, s1, h0, h1⟩ := h.sides_eq t
  obtain rfl := Option.some.inj (hs2.symm.trans hs)
  obtain ⟨c, hc, htm⟩ : ∃ c, [c0, c1][j]? = some c ∧ ∀ x y, c.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + j) x y)) := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨c0, rfl, h0⟩
    · exact ⟨c1, rfl, h1⟩
  have sh : ∀ {f : Nat → Option (Win × Nat)} {as : List Nat} {ls : List Loc}, (∀ a p, f a = some p → isTm p.1 = false) → (as.mapM fun a => do let (w, a) ← f a; (env k t).locate w 1 a) = some ls → ∀ l ∈ ls, NoCell k l := fun hf hm l hl => by
    obtain ⟨a, -, h2⟩ := mapM_mem hm l hl
    obtain ⟨⟨w, a'⟩, h3, h4⟩ := bind_iff.1 h2
    exact locate_nc (hf _ _ h3) h4
  have shc : ∀ c ∈ [c0, c1], ∀ a p, c.sh a = some p → isTm p.1 = false := fun c hc a p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> [rw [s0] at hp; rw [s1] at hp] <;> (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl)
  unfold Env.mmaReads at hr
  replace hr := bind_iff.1 hr; obtain ⟨c', hc', hr⟩ := hr
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hcm := List.mem_of_getElem? hc
  replace hr := bind_iff.1 hr; obtain ⟨as, has, hr⟩ := hr
  replace hr := bind_iff.1 hr; obtain ⟨bs, hbs, hr⟩ := hr
  have tail : ∀ {cs : List (List Loc × AsyncOperand)}, (do
      let A ← (scA.mapM ((env k t).locate (.sp .tmem) 1)).bind (fun x => x.mapM c.tm)
      let B ← ((scB n).mapM ((env k t).locate (.sp .tmem) 1)).bind (fun x => x.mapM c.tm)
      pure (as :: bs ++ cs ++ [(A, AsyncOperand.tmem), (B, AsyncOperand.tmem)]) : Option (List (List Loc × AsyncOperand))) = some rs →
      (∀ p ∈ cs, acc = true ∧ p.2 = .acc ∧ (env k t).mmaCells (mmaX at' va vx vb n 1 ia ib acc) c.tm 2 j = some p.1) → ∃ (c : Lachesis.Side Loc) (A B : List Loc), [c0, c1][j]? = some c ∧ (∀ x y, c.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + j) x y))) ∧ (A, .tmem) ∈ rs ∧ (B, .tmem) ∈ rs ∧ (∀ l, l ∈ A ↔ ∃ a ∈ scA, l = k.own (.cell (ld t.1 + j) (a / 2 ^ 16) (a % 2 ^ 16))) ∧ (∀ l, l ∈ B ↔ ∃ a ∈ scB n, l = k.own (.cell (ld t.1 + j) (a / 2 ^ 16) (a % 2 ^ 16))) ∧
      ∀ p ∈ rs, (∀ l ∈ p.1, NoCell k l) ∨ p = (A, .tmem) ∨ p = (B, .tmem) ∨ acc = true ∧ p.2 = .acc ∧ (env k t).mmaCells (mmaX at' va vx vb n 1 ia ib acc) c.tm 2 j = some p.1 := fun {cs} h9 hcs => by
    replace h9 := bind_iff.1 h9; obtain ⟨A, hA, h9⟩ := h9
    replace h9 := bind_iff.1 h9; obtain ⟨B, hB, h9⟩ := h9
    cases h9
    refine ⟨c, A, B, hc, htm, by simp, by simp, tm_mem h htm (fun a ha => ?_) hA, tm_mem h htm (fun a ha => ?_) hB, fun p hp => ?_⟩
    · have := scA_at a ha; omega
    · have := scB_at a (scB_sub hn a ha); omega
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ((hp | hp) | rfl | rfl)
      · obtain ⟨ls, h2, rfl⟩ := Option.map_eq_some_iff.1 has
        obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.1 h2
        exact .inl (sh (shc c hcm) h2)
      · obtain ⟨c2, h1, h2⟩ := mapM_mem hbs p hp
        obtain ⟨ls, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
        obtain ⟨_, -, h4⟩ := Option.bind_eq_some_iff.1 h3
        exact .inl (sh (shc c2 h1) h4)
      · exact .inr (.inr (.inr (hcs p hp)))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
  have hm : (mmaX at' va vx vb n 1 ia ib acc).m / [c0, c1].length = 128 := by change 256 / 2 = 128; decide
  simp only [hm] at hr
  clear hm
  cases acc with
  | false => exact tail (cs := []) hr (by simp)
  | true =>
    replace hr : (((env k t).mmaCells (mmaX at' va vx vb n 1 ia ib true) c.tm 2 j).map fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) >>= _ = some rs := hr
    replace hr := bind_iff.1 hr; obtain ⟨cs, hcs, hr⟩ := hr
    refine tail (cs := cs) hr fun p hp => ?_
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    split at hp
    · cases hp
    · rw [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl, h1⟩
end Lachesis.MegaMoeEightGpus
