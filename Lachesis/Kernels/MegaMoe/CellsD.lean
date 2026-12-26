import Kernels.MegaMoe.CellsC

/-! # What the grant and the free do to the cells -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {ρ : Valuation} {s s' : State} {r : Rec} {t u : Thread k}

/-- The cells of a block. -/
def CellOf (c : Nat) (l : Loc) : Prop := ∃ x < 128, ∃ y < 512, l = .cell c x y

/-- All of a block's cells, from address 0. -/
theorem span_cells (h : Setup k d C) (t : Thread k) : ∃ cs, (env k d t).span 0 tmemLanes (unitCols * 16) = some cs ∧ ∀ l, l ∈ cs ↔ CellOf t.1 l := by
  obtain ⟨cs, hcs, -⟩ := h.spanAll t (m := tmemLanes) (n := unitCols * 16) (by decide) (by decide)
  have key : ∀ x < 128, ∀ y < 512, (env k d t).locate (.sp .tmem) 1 (tmemAt 0 x y) = some (.cell t.1 x y) := fun x hx y hy => by
    have e : tmemAt 0 x y = 2 ^ 16 * x + y := by unfold tmemAt; omega
    have e1 : (2 ^ 16 * x + y) / 2 ^ 16 = x := by omega
    have e2 : (2 ^ 16 * x + y) % 2 ^ 16 = y := by omega
    rw [e, h.cellAt t (by rw [e1]; exact hx) (by rw [e2]; exact hy), e1, e2]
  refine ⟨cs, hcs, fun l => ⟨fun hl => ?_, fun ⟨x, hx, y, hy, e⟩ => ?_⟩⟩
  · obtain ⟨a, ha, h1⟩ := mapM_mem hcs l hl
    obtain ⟨x, hx, h2⟩ := List.mem_flatMap.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h2
    have hx : x < 128 := List.mem_range.1 hx
    have hy : y < 512 := List.mem_range.1 hy
    rw [key x hx y hy] at h1
    exact ⟨x, hx, y, hy, (Option.some.inj h1).symm⟩
  · have hm : tmemAt 0 x y ∈ (List.range tmemLanes).flatMap fun r => (List.range (unitCols * 16)).map (tmemAt 0 r) := List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have h3 := (Front.mapM_getElem? hcs).2 i
    rw [hi, Option.bind_some, key x hx y hy] at h3
    rw [e]; exact List.mem_of_getElem? h3.symm

/-- The two sides of a pair, as places. -/
theorem side_two (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) : ∃ c0 c1, ss = [c0, c1] ∧ (∀ x y, c0.tm (.cell t.1 x y) = some (.cell (ld t.1) x y)) ∧ (∀ x y, c1.tm (.cell t.1 x y) = some (.cell (ld t.1 + 1) x y)) := by
  rw [h.sides_eq t] at hs
  cases hs
  refine ⟨_, _, rfl, fun x y => ?_, fun x y => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e
    · have : ld t.1 = t.1.val := by unfold ld; omega
      simp only [e, this]; rfl
    · have : ld t.1 = pr t.1 := by unfold pr; omega
      simp only [e, this]; exact h.peer_cell t x y
  · rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e
    · have : ld t.1 + 1 = pr t.1 := by unfold pr; omega
      simp only [e, this]; exact h.peer_cell t x y
    · have : ld t.1 + 1 = t.1.val := by unfold ld; omega
      simp only [e, this]; rfl

theorem tm_cells {f : Loc → Option Loc} {c b : Nat} (hf : ∀ x y, f (.cell c x y) = some (.cell b x y)) {ls ls' : List Loc} (h : ls.mapM f = some ls') (hl : ∀ l, l ∈ ls ↔ CellOf c l) : ∀ l, l ∈ ls' ↔ CellOf b l := by
  intro l
  constructor
  · intro h1
    obtain ⟨l0, h2, h3⟩ := mapM_mem h l h1
    obtain ⟨x, hx, y, hy, rfl⟩ := (hl _).1 h2
    rw [hf] at h3; exact ⟨x, hx, y, hy, (Option.some.inj h3).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((hl _).2 ⟨x, hx, y, hy, rfl⟩)
    have h3 := (Front.mapM_getElem? h).2 i
    rw [hi, Option.bind_some, hf] at h3
    exact List.mem_of_getElem? h3.symm

/-- **What the grant records**: the word of the pair's allocators, then all cells of both blocks. -/
theorem alloc_even (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) (hn : s.val (env k d t) n = some 512) (h0 : ln t = 0) (hr : rk t = 0) (hf : r.fails = false ∨ 2 < r.own.length) :
    ∃ (b : Nat) (v0 v2 : Val) (cs : List Loc), r.own[2]? = some [.acc (grantA (ld t.1) b v0)] ∧ r.own[3]? = some [.acc ⟨cs, .rmw .weak (.alloc b 16) none v2⟩] ∧ ((Cond.room 16).eval v0 = some true → v0.fits b 16) ∧ (b = 0 → ∀ l, l ∈ cs ↔ CellOf (ld t.1) l ∨ CellOf (ld t.1 + 1) l) := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := h.alloc_word t hla
  replace h1 := bind_iff.1 h1; obtain ⟨x, hx, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ld0, hld, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ss, hss, h1⟩ := h1
  have hss' := hss
  rw [h.sides_eq t] at hss
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  have hpr : (env k d t).pair = some (pairOf k.clusters t.1) := h.pair_eq t
  have hhand : (pairOf k.clusters t.1).hand = .hand (ld t.1) := by
    change Loc.hand (k.clusters.cta t.1 (k.clusters.rank t.1 - k.clusters.rank t.1 % 2)) = _
    rw [h.rank (h.cta t), show t.1.val % 2 - t.1.val % 2 % 2 = 0 by omega, h.ctaOf (h.cta t) (by decide)]; rfl
  have hodd : ((env k d t).side == 1) = false := by rw [h.side t]; change (rk t == 1) = false; rw [hr]; rfl
  rw [ite_eq_left ((leads_iff h t).2 h0), hodd] at h2
  simp only [hpr, Option.toList_some, List.map_cons, List.map_nil, hhand, Bool.false_eq_true, ite_false] at h2
  replace h2 := bind_iff.1 h2; obtain ⟨_, h3, h2⟩ := h2
  replace h2 := bind_iff.1 h2; obtain ⟨cs, h4, h2⟩ := h2
  have h2 := (Option.some.inj h2).symm
  rcases meet_two (N.mask_at hl) h1 with ⟨l2, h5⟩ | h5
  swap
  · exfalso
    rcases hf with hf | hf
    · rw [fails_iff, h5] at hf; exact hf [.fail] (by simp) (by simp)
    · rw [h5] at hf; simp at hf
  rw [h2] at h5
  obtain ⟨c0, c1, rfl, hc0, hc1⟩ := side_two h hss'
  refine ⟨pick.num 0, told.own 2, told.own 4, cs.flatten, by rw [h5]; rfl, by rw [h5]; rfl, guard_iff.1 h3, fun hb l => ?_⟩
  obtain ⟨sp, hsp, hsp2⟩ := span_cells h t
  rw [hb] at h4
  simp only [Nat.mul_zero, hsp, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h4
  replace h4 := bind_iff.1 h4; obtain ⟨x0, k0, h4⟩ := h4
  replace h4 := bind_iff.1 h4; obtain ⟨x2, h4, k2⟩ := h4
  replace h4 := bind_iff.1 h4; obtain ⟨x1, k1, h4⟩ := h4
  cases h4; cases k2
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  rw [tm_cells hc0 k0 hsp2, tm_cells hc1 k1 hsp2]

/-- What the free records: the word of the pair's allocators and all its own block's cells. -/
theorem dealloc_cells (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .dealloc a n)) (ha : s.val (env k d t) a = some 0) (hn : s.val (env k d t) n = some 512) (h0 : ln t = 0) (hf : r.fails = false ∨ 2 < r.own.length) :
    ∃ (v0 v1 : Val) (cs : List Loc), r.own[2]? = some [.acc (freeA (ld t.1) (rk t) v0), .acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v1⟩] ∧ ∀ l, l ∈ cs ↔ CellOf t.1 l := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨t0, h2, h1⟩ := h1
  rw [ha] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := h.alloc_word t hla
  have hside : (env k d t).side = rk t := h.side t
  rw [hside] at h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  rw [ite_eq_left ((leads_iff h t).2 h0)] at h2
  replace h2 := bind_iff.1 h2; obtain ⟨cs, h3, h2⟩ := h2
  have h2 := (Option.some.inj h2).symm
  rcases meet_two (N.mask_at hl) h1 with ⟨l2, h5⟩ | h5
  swap
  · exfalso
    rcases hf with hf | hf
    · rw [fails_iff, h5] at hf; exact hf [.fail] (by simp) (by simp)
    · rw [h5] at hf; simp at hf
  rw [h2] at h5
  obtain ⟨sp, hsp, hsp2⟩ := span_cells h t
  obtain rfl := Option.some.inj (h3.symm.trans hsp)
  exact ⟨told.own 2, told.own 3, cs, by rw [h5]; rfl, hsp2⟩
end Lachesis.MegaMoe
