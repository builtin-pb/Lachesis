import Kernels.MegaMoeEightGpus.DataDef
import Kernels.MegaMoeEightGpus.DataTiles

/-! # The maps by their numbers, and where the scales of rows and matrices are -/

namespace Lachesis.MegaMoeEightGpus
open Front

set_option maxRecDepth 100000

/-! ## What each kind of task takes -/

/-- Where the rows lie that tasks of a kind take, how long a row is, and where the scales begin. -/
def Field.off (F : Field) (second : Bool) : Nat := if second then F.inner else F.row
def Field.scaleOff (F : Field) (second : Bool) : Nat := if second then F.innerScale else F.scale
def wideOf (second : Bool) : Nat := if second then 3072 else 7168
def highOf (second : Bool) : Nat := if second then 7168 else 6144
/-- How many rows the field has room for. -/
def linesOf (own : Bool) : Nat := if own then 17280 else 122880
/-- The matrix, and its scales. -/
def matOf (own second : Bool) : Arr := if own then (if second then .sharedSecond else .sharedFirst) else if second then .second else .first
def matScaleOf (own second : Bool) : Arr := if own then (if second then .sharedSecondScale else .sharedFirstScale) else if second then .secondScale else .firstScale
/-- How many matrices of the one shape the rank has in it. -/
def manyOf (own : Bool) : Nat := if own then 1 else 48
/-- The first of the kind's five maps among the parameters. -/
def mapNo (own second : Bool) : Nat := 5 + (if own then 9 else 0) + if second then 5 else 0

section
variable {b : Nat} {a : Arr → Nat} {m : Tmap}
/-- **The maps**: of the rows, whole tiles or of fewer rows; of their scales; of the matrix and of its scales. -/
theorem map_is (own second : Bool) :
    ((2 ^ 42 + 2 ^ 18 * mapNo own second, m) ∈ placed b a → m = lineMap (b + (fieldOf own).off second) (wideOf second) (linesOf own) 128 96) ∧
    ((2 ^ 42 + 2 ^ 18 * (mapNo own second + 1), m) ∈ placed b a → m = scaleMap (b + (fieldOf own).scaleOff second) (fieldOf own).column (wideOf second / 128) 256) ∧
    ((2 ^ 42 + 2 ^ 18 * (mapNo own second + 2), m) ∈ placed b a → m = if own then sharedMap (a (matOf own second)) (highOf second) (wideOf second) else expertMap (a (matOf own second)) (highOf second) (wideOf second)) ∧
    ((2 ^ 42 + 2 ^ 18 * (mapNo own second + 3), m) ∈ placed b a → m = scaleMap (a (matScaleOf own second)) (highOf second) (wideOf second / 128 * manyOf own) 128) ∧
    ∀ q < 11, (2 ^ 42 + (6029312 + 1792 * (kindOf own second - 1) + 128 * q), m) ∈ placed b a → m = lineMap (b + (fieldOf own).off second) (wideOf second) (linesOf own) 128 (8 * (q + 1)) := by
  suffices h : ∀ n, (n, m) ∈ placed b a → (n = 2 ^ 42 + 2 ^ 18 * mapNo own second → m = lineMap (b + (fieldOf own).off second) (wideOf second) (linesOf own) 128 96) ∧
    (n = 2 ^ 42 + 2 ^ 18 * (mapNo own second + 1) → m = scaleMap (b + (fieldOf own).scaleOff second) (fieldOf own).column (wideOf second / 128) 256) ∧
    (n = 2 ^ 42 + 2 ^ 18 * (mapNo own second + 2) → m = if own then sharedMap (a (matOf own second)) (highOf second) (wideOf second) else expertMap (a (matOf own second)) (highOf second) (wideOf second)) ∧
    (n = 2 ^ 42 + 2 ^ 18 * (mapNo own second + 3) → m = scaleMap (a (matScaleOf own second)) (highOf second) (wideOf second / 128 * manyOf own) 128) ∧
    ∀ q < 11, n = 2 ^ 42 + (6029312 + 1792 * (kindOf own second - 1) + 128 * q) → m = lineMap (b + (fieldOf own).off second) (wideOf second) (linesOf own) 128 (8 * (q + 1)) by
    refine ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2.1 rfl, fun hm => (h _ hm).2.2.1 rfl, fun hm => (h _ hm).2.2.2.1 rfl, fun q hq hm => (h _ hm).2.2.2.2 q hq rfl⟩
  intro n hm
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    have hpl : place i = 2 ^ 42 + 2 ^ 18 * (i + 1) := rfl
    rw [hpl] at h4
    simp only [eighteen, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> obtain ⟨rfl, rfl⟩ := h3 <;> subst h4 <;> cases own <;> cases second <;>
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun q hq h => ?_⟩ <;> first | rfl | (exfalso; simp only [mapNo, kindOf, Bool.false_eq_true, ite_true, ite_false] at h; omega)
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    obtain ⟨⟨⟨off, w, l⟩, s⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q', h7, h8⟩ := List.mem_map.1 h6
    rw [List.mem_range] at h7
    injection h8 with h8 h9
    subst h9
    have hpl : place 22 = 2 ^ 42 + 6029312 := rfl
    rw [hpl] at h4
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
    rcases h5 with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;> cases own <;> cases second <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun q hq h => ?_⟩ <;>
      simp only [mapNo, kindOf, Bool.false_eq_true, ite_true, ite_false] at h <;> first | (exfalso; omega) | (obtain rfl : q = q' := by omega
                                                                                                              rfl)
end

end Lachesis.MegaMoeEightGpus
