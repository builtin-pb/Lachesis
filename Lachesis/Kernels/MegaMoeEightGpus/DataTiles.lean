import Kernels.MegaMoeEightGpus.DataTile
import Kernels.MegaMoeEightGpus.Layer

/-! # The tiles of the loaders: which byte of rows, matrix or scales stands at each place of a stage -/

namespace Lachesis.MegaMoeEightGpus
open Front

set_option maxRecDepth 100000

variable {a sh : Nat} {ps : List (Option Nat × Nat)} {p : Option Nat × Nat}

theorem turn_low {R : Nat} (h : R < 128) : turn R < 128 := by unfold turn; omega
theorem turn_low' {R : Nat} (h : R < 192) : turn R < 256 := by unfold turn; omega
theorem turn_add {X R : Nat} (hX : X % 128 = 0) (h : R < 128) : turn (X + R) = X + turn R := by unfold turn; omega

/-- **Rows**: 128 of their numbers, `box` rows from row `T` on. -/
theorem line_tile {w l box q T m z : Nat} (h : (lineMap a w l 128 box).bytes [((128 * q : Nat) : Int), (T : Int)] sh = some ps) (hm : p ∈ ps) (hs : sh % 1024 = 0) (hz : z < 128) (hp : p.2 = sh + swung m z) (hq : 128 * q + 128 ≤ w) (hT : T + box ≤ l) : p.1 = some (a + (w * (T + m) + (128 * q + z))) := by
  obtain ⟨x, hx, y, hy, b, hb, h1, h2⟩ := tile_mem2 (m := lineMap a w l 128 box) (a0 := ⟨w, 1, 128, 1⟩) (a1 := ⟨l, w, box, 1⟩) (snugs.1) rfl rfl rfl ⟨rfl, rfl⟩ h hm hq hT
  have hb : b < 1 := hb
  obtain rfl : b = 0 := by omega
  have hx : x < 128 := hx
  have e : swz (lineMap a w l 128 box) (sh + ((y * 128 + x) * 1 + 0)) = swz (lineMap a w l 128 box) (sh + (128 * m + z)) := by
    rw [swz_swung ⟨rfl, rfl⟩ hs hz, ← hp]; exact h1.symm
  have := swz_back ⟨by change 128 / 16 * 16 ≤ 128; decide, by change 0 < 128 / 16; decide⟩ e
  obtain ⟨rfl, rfl⟩ : y = m ∧ x = z := by omega
  rw [h2]
  congr 1
  change a + ((128 * q + x) * 1 + (T + y) * w) + 0 = _
  ring
/-- **Scales**, `box` words of column `q` from word `X` on. -/
theorem scale_tile {l c box q X y z : Nat} (h : (scaleMap a l c box).bytes [(X : Int), (q : Int)] sh = some ps) (hbox : box = 128 ∨ box = 256) (hm : p ∈ ps) (hz : z < 4) (hp : p.2 = sh + (4 * y + z)) (hq : q < c) (hX : X + box ≤ l) : y < box ∧ p.1 = some (a + (4 * (l * q + (X + y)) + z)) := by
  have hsn : snug (scaleMap a l c box) = true := by rcases hbox with rfl | rfl <;> [exact snugs.2.2.1; exact snugs.2.1]
  obtain ⟨x, hx, y', hy, b, hb, h1, h2⟩ := tile_mem2 (a0 := ⟨l, 4, box, 1⟩) (a1 := ⟨c, 4 * l, 1, 1⟩) hsn rfl rfl rfl ⟨rfl, rfl⟩ h hm hX hq
  have hb : b < 4 := hb
  have hy : y' < 1 := hy
  have hx : x < box := hx
  obtain rfl : y' = 0 := by omega
  rw [swz_flat ⟨rfl, rfl⟩, hp] at h1
  have h1 : sh + (4 * y + z) = sh + ((0 * box + x) * 4 + b) := h1
  obtain ⟨rfl, rfl⟩ : x = y ∧ b = z := by omega
  refine ⟨hx, ?_⟩
  rw [h2]
  congr 1
  change a + ((X + x) * 4 + (q + 0) * (4 * l)) + b = _
  ring
/-- **The shared expert's matrix**, FP8: 128 numbers of 128 rows from row `X` on, all in one half. -/
theorem shared_tile {n w q X R z : Nat} (h : (sharedMap a n w).bytes [((128 * q : Nat) : Int), ((X % (n / 2) : Nat) : Int), ((X / (n / 2) : Nat) : Int), ((0 : Nat) : Int)] sh = some ps) (hm : p ∈ ps) (hs : sh % 1024 = 0) (hz : z < 128) (hp : p.2 = sh + swung R z) (hq : 128 * q + 128 ≤ w)
    (hX : X % (n / 2) + 128 ≤ n / 2) (hX' : X / (n / 2) < 2) : p.1 = some (a + (w * (X + R) + (128 * q + z))) := by
  obtain ⟨x, hx, y, hy, b, hb, h1, h2⟩ := tile_mem4 (m := sharedMap a n w) (a0 := ⟨w, 1, 128, 1⟩) (a1 := ⟨n / 2, w, 128, 1⟩) (a2 := ⟨2, n / 2 * w, 1, 1⟩) (a3 := ⟨1, n * w, 1, 1⟩) (snugs.2.2.2.1) rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ Nat.one_pos (c0 := 128 * q) (Nat.mul_one _).symm h hm hq hX hX' Nat.one_pos
  have hb : b < 1 := hb
  obtain rfl : b = 0 := by omega
  have hx : x < 128 := hx
  have e : swz (sharedMap a n w) (sh + ((y * 128 + x) * (1 + 0) + 0)) = swz (sharedMap a n w) (sh + (128 * R + z)) := by
    rw [swz_swung ⟨rfl, rfl⟩ hs hz, ← hp]; exact h1.symm
  have := swz_back ⟨by change 128 / 16 * 16 ≤ 128; decide, by change 0 < 128 / 16; decide⟩ e
  obtain ⟨rfl, rfl⟩ : y = R ∧ x = z := by omega
  rw [h2]
  congr 1
  change a + ((128 * q + x) * 1 + ((X % (n / 2) + y) * w + (X / (n / 2) * (n / 2 * w) + 0 * (n * w)))) + 0 = _
  have e2 : (X % (n / 2) + y) * w + X / (n / 2) * (n / 2 * w) = w * (X + y) := by
    calc _ = (n / 2 * (X / (n / 2)) + X % (n / 2) + y) * w := by ring
      _ = _ := by rw [Nat.div_add_mod]; ring
  have e3 : (X % (n / 2) + y) * w + (X / (n / 2) * (n / 2 * w) + 0 * (n * w)) = w * (X + y) := by rw [Nat.zero_mul, Nat.add_zero, e2]
  rw [e3]; omega
/-- **An expert's matrix**, FP4: 128 numbers of 128 rows are 64 bytes a row, eight in each sixteen of the stage. -/
theorem expert_tile {n w e q X R z b : Nat} (h : (expertMap a n w).bytes [((128 * q : Nat) : Int), ((X % (n / 2) : Nat) : Int), ((X / (n / 2) : Nat) : Int), (e : Int)] sh = some ps) (hm : p ∈ ps) (hs : sh % 1024 = 0) (hz : z < 8) (hb8 : b < 8) (hp : p.2 = sh + swung R (16 * z + b)) (hq : 128 * q + 128 ≤ w)
    (hn : n = 2 * (n / 2)) (hX : X % (n / 2) + 128 ≤ n / 2) (hX' : X / (n / 2) < 2) (he : e < 48) : p.1 = some (a + ((e * n + (X + R)) * (w / 2) + (64 * q + (8 * z + b)))) := by
  obtain ⟨x, hx, y, hy, b', hb, h1, h2⟩ := tile_mem4 (m := expertMap a n w) (a0 := ⟨w / 16, 8, 8, 1⟩) (a1 := ⟨n / 2, w / 2, 128, 1⟩) (a2 := ⟨2, n / 2 * (w / 2), 1, 1⟩) (a3 := ⟨48, n * (w / 2), 1, 1⟩) (snugs.2.2.2.2) rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide : 0 < 16) (c0 := 8 * q)
    (by change 128 * q = 8 * q * 16; ring) h hm (by change 8 * q + 8 ≤ w / 16; omega) hX hX' he
  have hb : b' < 8 := hb
  have hx : x < 8 := hx
  have e1 : swz (expertMap a n w) (sh + ((y * 8 + x) * (8 + 8) + b')) = swz (expertMap a n w) (sh + (128 * R + (16 * z + b))) := by
    rw [swz_swung ⟨rfl, rfl⟩ hs (by omega), ← hp]; exact h1.symm
  have := swz_back ⟨by change 128 / 16 * 16 ≤ 128; decide, by change 0 < 128 / 16; decide⟩ e1
  obtain ⟨rfl, rfl, rfl⟩ : y = R ∧ x = z ∧ b' = b := by omega
  rw [h2]
  congr 1
  change a + ((8 * q + x) * 8 + ((X % (n / 2) + y) * (w / 2) + (X / (n / 2) * (n / 2 * (w / 2)) + e * (n * (w / 2))))) + b' = _
  have e2 : (X % (n / 2) + y) * (w / 2) + (X / (n / 2) * (n / 2 * (w / 2)) + e * (n * (w / 2))) = (e * n + (X + y)) * (w / 2) := by
    calc _ = (e * n + (n / 2 * (X / (n / 2)) + X % (n / 2) + y)) * (w / 2) := by ring
      _ = _ := by rw [Nat.div_add_mod]
  rw [e2]; omega
end Lachesis.MegaMoeEightGpus
