import Proofs.Kit.Launch

/-!
# Rectangles and lanes of Tensor Memory

For `KLaunch.env`, the launch locates each row and column in its CTA. A rectangular span therefore records all its cells in order. Each unmasked row of D and a lane of `.32x32b` reduce to the same indexing. The lane condition is on the warp within the warpgroup, so repeated warpgroup numbers do not shift the lane.
-/

namespace Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c t a m n row col off : Nat} {l : Loc}

/-- The row-major list of cells in a column interval of the first `m` lanes. -/
def rectangle (c a m n : Nat) : List Loc :=
  (List.range m).flatMap fun r => (List.range n).map fun j => .cell c r (a+j)

theorem mem_rectangle : l ∈ rectangle c a m n ↔
    ∃ r < m, ∃ j < n, l = .cell c r (a+j) := by
  simp [rectangle, List.mem_flatMap, eq_comm]

theorem cell_rectangle : Loc.cell c row col ∈ rectangle t a m n ↔
    c = t ∧ row < m ∧ a ≤ col ∧ col < a+n := by
  rw [mem_rectangle]
  constructor
  · rintro ⟨r, hr, j, hj, e⟩
    obtain ⟨rfl,rfl,rfl⟩ := Loc.cell.inj e
    exact ⟨rfl, hr, by omega, by omega⟩
  · rintro ⟨rfl, hr, hc, he⟩
    exact ⟨row, hr, col-a, by omega, by rw [Nat.add_sub_of_le hc]⟩

theorem rectangle_nonempty (hm : 0 < m) (hn : 0 < n) : rectangle c a m n ≠ [] := by
  have h : Loc.cell c 0 a ∈ rectangle c a m n := cell_rectangle.mpr ⟨rfl, hm, le_rfl, by omega⟩
  exact List.ne_nil_of_mem h

theorem locate_cell {a : Nat} (ℓ : KLaunch) (d : KDecoded) (c t : Nat)
    (hr : a / 2^16 < 128) (hc : a % 2^16 < 512) :
    (ℓ.env d c t).locate (.sp .tmem) 1 a = some (.cell c (a / 2^16) (a % 2^16)) := by
  change (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .tmem) 1 a = _
  simp only [Vars.locateIn, hr, hc, and_self, ↓reduceIte]

/-- No wrap, nor any carry into the next row. -/
theorem tmemAt_parts (hr : off + row < 128) (hc : a + col < 512) :
    tmemAt (2^16 * off + a) row col / 2^16 = off + row ∧
    tmemAt (2^16 * off + a) row col % 2^16 = a + col := by
  unfold tmemAt
  omega

theorem locate_tmemAt (ℓ : KLaunch) (d : KDecoded) (c t : Nat)
    (hr : off + row < 128) (hc : a + col < 512) :
    (ℓ.env d c t).locate (.sp .tmem) 1 (tmemAt (2^16 * off + a) row col) =
      some (.cell c (off + row) (a + col)) := by
  obtain ⟨h1,h2⟩ := tmemAt_parts hr hc
  rw [locate_cell ℓ d c t (by rwa [h1]) (by rwa [h2]), h1, h2]

theorem locate_span (ℓ : KLaunch) (d : KDecoded) (c t : Nat) (hm : m ≤ 128) (ha : a+n ≤ 512) :
    (ℓ.env d c t).span a m n = some (rectangle c a m n) := by
  let f (x : Nat) : Loc := .cell c (x / 2^16) (x % 2^16)
  let xs := (List.range m).flatMap fun r => (List.range n).map (tmemAt a r)
  have hp {r j : Nat} (hr : r < m) (hj : j < n) :
      tmemAt a r j / 2^16 = r ∧ tmemAt a r j % 2^16 = a + j := by
    simpa using tmemAt_parts (a := a) (col := j) (row := r) (off := 0) (by omega) (by omega)
  have he : xs.map f = rectangle c a m n := by
    unfold xs rectangle
    rw [List.map_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r hr
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    obtain ⟨h1,h2⟩ := hp (List.mem_range.mp hr) (List.mem_range.mp hj)
    simp only [f, Function.comp_apply, h1,h2]
  rw [← he]
  apply mapM_some
  intro x hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨r,hr,j,hj,rfl⟩ := hx
  obtain ⟨h1,h2⟩ := hp hr hj
  exact locate_cell ℓ d c t (by rw [h1]; omega) (by rw [h2]; omega)

/-- A single CTA's D, including masked and strided rows: each element the unit writes at its row's lane. -/
theorem locate_D (ℓ : KLaunch) (d : KDecoded) (c t : Nat) {x : Mma}
    (hd : x.d = 2^16 * off + a) (hr : ∀ p ∈ x.cells, off + x.dRow p.1 < 128) (hc : a + x.n ≤ 512) :
    (ℓ.env d c t).mmaCells x = some (x.cells.map fun p => Loc.cell c (off + x.dRow p.1) (a + p.2)) := by
  unfold Env.mmaCells
  apply mapM_some
  rintro ⟨r, j⟩ h
  have hj := (Mma.mem_cells.1 h).2.1
  simpa [Mma.dAt, hd] using locate_tmemAt ℓ d c t (a := a) (col := j) (hr _ h) (by omega)

/-- A lane's consecutive words of the `.32x32b` shape, indexed by the lane within the warpgroup. -/
theorem locate_lane (ℓ : KLaunch) (d : KDecoded) (c t h : Nat) (ha : a+n ≤ 512) :
    (ℓ.env d c t).tcCells .s32x32b false n (2^16 * (32 * (t / 32 % 4)) + a) h =
      some ((List.range n).map fun j => .cell c (t % 128) (a+j)) := by
  simp only [Env.tcCells, Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_cons, List.map_nil, one_mul,
    reduceCtorEq, false_and, ite_false, add_zero, ← List.map_eq_flatMap, List.mapM_map]
  apply mapM_some
  intro j hj
  have h1 : 32 * (t / 32 % 4) + t % 32 = t % 128 := by omega
  have h2 : (t % 128) / 32 = t / 32 % 4 := by omega
  have hr : 32 * (t / 32 % 4) + t % 32 < 128 := by omega
  have hc : a+j < 512 := by rw [List.mem_range] at hj; omega
  have hz := (tmemAt_parts hr hc).1
  have hp := locate_tmemAt ℓ d c t hr hc
  rw [h1] at hp
  simp only [Function.comp_apply, TcShape.off, Env.lane, show (ℓ.env d c t).tid = t from rfl, hz, h1, h2, ↓reduceIte,
    hp]

end Lachesis.Front
