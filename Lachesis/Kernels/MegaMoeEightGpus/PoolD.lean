import Kernels.MegaMoeEightGpus.Alone
import Kernels.MegaMoeEightGpus.Tile
import Kernels.MegaMoeEightGpus.Ops

/-! # The ring's rows, scales and maps, in numbers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- The word among 256 in which row `r` of a tile keeps a scale. -/
def scr (r : Nat) : Nat := (r / 128) * 128 + (r % 32) * 4 + r / 32 % 4
theorem scr_back : ∀ r < 192, scr r / 128 * 128 + scr r / 4 % 32 + scr r % 4 * 32 = r := by decide +kernel
theorem scr_inj {r r' : Nat} (h : r < 192) (h' : r' < 192) (e : scr r = scr r') : r = r' := by rw [← scr_back r h, ← scr_back r' h', e]
theorem scr_lt {r : Nat} (h : r < 192) : scr r < 256 := by unfold scr; omega
/-- For a task of kind 1 to 4: the map of the whole tiles, that of their scales, where the rows lie and how long each is, and where the scales and how many words a column and how many columns. -/
def mapA (kd : Nat) : Nat := [0, 1310720, 2621440, 3670016, 4980736].getD kd 0
def mapS (kd : Nat) : Nat := [0, 1572864, 2883584, 3932160, 5242880].getD kd 0
def rowsA (kd : Nat) : Nat × Nat := [(0, 0), (391748352, 7168), (1493244672, 3072), (165449472, 7168), (325393152, 3072)].getD kd (0, 0)
def rowsS (kd : Nat) : Nat × Nat × Nat := [(0, 0, 0), (1272552192, 983040, 56), (1870732032, 983040, 24), (294427392, 138240, 56), (378477312, 138240, 24)].getD kd (0, 0, 0)
/-- What a line's number of a map gives, its place among the parameters. -/
def mapAtT (v : Nat) : Term := .ternary .selp (.binary (.add 64) (.binary (.sub 64) (.var v) (.lit 0)) (.lit 4398046511104)) (.lit 18446744073709551615) (.binary (.setp .lt 64 false) (.binary (.sub 64) (.var v) (.lit 0)) (.lit 16777216))
theorem mapAtT_eval {ρ : Valuation} {v x : Nat} (hv : ρ v = x) (hx : x < 2 ^ 24) : (mapAtT v).eval ρ = 2 ^ 42 + x := by
  simp only [mapAtT, Term.eval, hv, op_sel, op_add, op_lt]
  rw [op_sub _ _ _ (by omega), Nat.sub_zero, ite_eq_left (show x % 2 ^ 64 % 2 ^ 64 < 16777216 % 2 ^ 64 by omega), ite_eq_right (by decide)]; omega
theorem toInt_low {x : Nat} (h : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
/-- **A byte of a tile of two coordinates** lies in the tile's box. -/
theorem tile_two {m : Tmap} {c0 c1 : Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes [c0, c1] sh = some ps) {a0 a1 : Axis} (ha : m.axes = [a0, a1]) (h1 : a1.step = 1) (hp : m.pack = 1) : ∀ p ∈ ps, ∀ g, p.1 = some g →
    ∃ x y b : Nat, x < a0.size ∧ y < a1.size ∧ c1 ≤ y ∧ (y : Int) < c1 + a1.box ∧ c0 ≤ x ∧ (a0.step = 1 → (x : Int) < c0 + a0.box) ∧ b < a0.stride ∧ g = m.base + (x * a0.stride + y * a1.stride) + b := by
  unfold Tmap.bytes at h
  simp only [ha, List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  intro p hpm g hg
  obtain ⟨⟨q, i⟩, h2, h3⟩ := List.mem_flatMap.1 hpm
  obtain ⟨b, h4, rfl⟩ := List.mem_map.1 h3
  rw [List.mem_range] at h4
  have h5 := List.fst_mem_of_mem_zipIdx h2
  simp only [List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h5
  obtain ⟨q1, ⟨_, rfl, j1, h6, rfl⟩, j0, h7, rfl⟩ := h5
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨g0, h8, rfl⟩ := hg
  simp only [hp, List.modifyHead_cons, Nat.cast_one, Int.ediv_one, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons, List.sum_nil, Nat.add_zero] at h8
  split at h8
  swap
  · cases h8
  rename_i hall
  cases h8
  rw [h1] at hall h6
  refine ⟨(c0 + (j0 * a0.step : Nat)).toNat, (c1 + (j1 * 1 : Nat)).toNat, b, by omega, by omega, by omega, by omega, ?_, fun h0 => ?_, h4, by rw [h1]⟩
  · have := Int.natCast_nonneg (j0 * a0.step); omega
  · rw [h0] at h7 hall ⊢; omega
end Lachesis.MegaMoeEightGpus
