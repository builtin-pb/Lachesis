import Kernels.MegaMoe.LoadH

/-! # Which byte of a tensor each byte of a tile is -/

namespace Lachesis.MegaMoe
open Front

set_option maxRecDepth 100000

/-- Where a tile's byte `l` is put: its row's 16 bytes exchanged. -/
def swz (m : Tmap) (l : Nat) : Nat := l ^^^ l / 128 % (m.span / m.atom) * m.atom

/-- **A tile's bytes**, one by one: of the sample with the offsets `q`, its byte `b`. -/
theorem tile_mem {m : Tmap} (ht : tight m = true) {a0 : Axis} {as : List Axis} (ha : m.axes = a0 :: as) (hp : m.pack = 1) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) :
    ∃ (q : List Nat) (i b : Nat), (m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]])[i]? = some q ∧ b < a0.stride ∧ p.2 = swz m (sh + (i * a0.stride + b)) ∧
      p.1 = (if (((cs.zip m.axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)).all (fun (x, a) => 0 ≤ x ∧ x < a.size) then some (m.base + ((((cs.zip m.axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)).map fun (x, a) => x.toNat * a.stride).sum) else none).map (· + b) := by
  obtain ⟨a, hhead, ht⟩ := (Option.any_eq_true _ _).1 ht
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ht
  obtain ⟨hpad, hpitch⟩ := ht
  obtain rfl : a0 = a := by rw [ha] at hhead; exact Option.some.inj hhead
  unfold Tmap.bytes at h
  simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  have h := Option.some.inj h
  rw [← h] at hm
  obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hm
  obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
  have hcs : cs.modifyHead (· / (m.pack : Int)) = cs := by rw [hp]; cases cs <;> simp
  refine ⟨q, i, b, (List.mk_mem_zipIdx_iff_getElem?.1 h1), List.mem_range.1 h3, ?_, ?_⟩
  · unfold swz
    have : sh + i / ((a0.box + a0.step - 1) / a0.step) * m.pitch + i % ((a0.box + a0.step - 1) / a0.step) * (a0.stride + m.pad) + b = sh + (i * a0.stride + b) := by
      rw [hpitch, hpad, Nat.add_zero]
      generalize (a0.box + a0.step - 1) / a0.step = n
      have := Nat.div_add_mod i n
      calc _ = sh + ((n * (i / n) + i % n) * a0.stride + b) := by ring
        _ = _ := by rw [this]
    simp only [this]
  · simp only [hcs]

/-- The offsets of a box, the first axis fastest. -/
theorem box_two {B0 B1 i : Nat} {tl q : List Nat} (h : ((List.range B1).flatMap fun y => (List.range B0).map fun x => x :: y :: tl)[i]? = some q) : ∃ y < B1, ∃ x < B0, i = y * B0 + x ∧ q = x :: y :: tl := by
  induction B1 generalizing i with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h
    have hl : ((List.range n).flatMap fun y => (List.range B0).map fun x => x :: y :: tl).length = n * B0 := by
      simp [List.length_flatMap]
    by_cases hi : i < n * B0
    · rw [List.getElem?_append_left (by rw [hl]; exact hi)] at h
      obtain ⟨y, h1, r⟩ := ih h; exact ⟨y, by omega, r⟩
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
      rw [List.length_range] at h3
      rw [List.getElem_range] at h4
      exact ⟨n, Nat.lt_succ_self n, i - n * B0, h3, by omega, by rw [← h2, ← h4]⟩

/-- **A tile of two axes**, inside its tensor. -/
theorem tile_mem2 {m : Tmap} (ht : tight m = true) {a0 a1 : Axis} (ha : m.axes = [a0, a1]) (h0 : a0.step = 1) (h1 : a1.step = 1) (hp : m.pack = 1) {c0 c1 sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes [(c0 : Int), (c1 : Int)] sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) (hi0 : c0 + a0.box ≤ a0.size) (hi1 : c1 + a1.box ≤ a1.size) :
    ∃ x < a0.box, ∃ y < a1.box, ∃ b < a0.stride, p.2 = swz m (sh + ((y * a0.box + x) * a0.stride + b)) ∧ p.1 = some (m.base + ((c0 + x) * a0.stride + (c1 + y) * a1.stride) + b) := by
  obtain ⟨q, i, b, g1, g2, g3, g4⟩ := tile_mem ht ha hp h hm
  rw [ha] at g1 g4
  simp only [List.foldr_cons, List.foldr_nil, h0, h1, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map] at g1
  obtain ⟨y, hy, x, hx, rfl, rfl⟩ := box_two (tl := []) (by simpa using g1)
  refine ⟨x, hx, y, hy, b, g2, g3, ?_⟩
  rw [g4, ite_eq_left]
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, Nat.mul_one, Option.map_some]
    congr 1
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, h0, h1, Nat.mul_one, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **A tile of a matrix in halves**: rows of one half of one matrix. -/
theorem tile_mem4 {m : Tmap} (ht : tight m = true) {a0 a1 a2 a3 : Axis} (ha : m.axes = [a0, a1, a2, a3]) (h0 : a0.step = 1) (h1 : a1.step = 1) (h2 : a2.step = 1 ∧ a2.box = 1) (h3 : a3.step = 1 ∧ a3.box = 1) (hp : m.pack = 1) {c0 c1 c2 c3 sh : Nat} {ps : List (Option Nat × Nat)}
    (h : m.bytes [(c0 : Int), (c1 : Int), (c2 : Int), (c3 : Int)] sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) (hi0 : c0 + a0.box ≤ a0.size) (hi1 : c1 + a1.box ≤ a1.size) (hi2 : c2 < a2.size) (hi3 : c3 < a3.size) :
    ∃ x < a0.box, ∃ y < a1.box, ∃ b < a0.stride, p.2 = swz m (sh + ((y * a0.box + x) * a0.stride + b)) ∧ p.1 = some (m.base + ((c0 + x) * a0.stride + ((c1 + y) * a1.stride + (c2 * a2.stride + c3 * a3.stride))) + b) := by
  obtain ⟨q, i, b, g1, g2, g3, g4⟩ := tile_mem ht ha hp h hm
  rw [ha] at g1 g4
  simp only [List.foldr_cons, List.foldr_nil, h0, h1, h2.1, h2.2, h3.1, h3.2, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.range_one, List.map_cons, List.map_nil] at g1
  obtain ⟨y, hy, x, hx, rfl, rfl⟩ := box_two (tl := [0, 0]) (by simpa using g1)
  refine ⟨x, hx, y, hy, b, g2, g3, ?_⟩
  rw [g4, ite_eq_left]
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2.1, h3.1, Nat.mul_one, Nat.cast_zero, add_zero, Option.map_some]
    congr 1
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, h0, h1, h2.1, h3.1, Nat.mul_one, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- What a place in a stage says of the tile's byte: the exchange undone. -/
theorem swz_back {m : Tmap} (hs : m.span / m.atom * m.atom ≤ 128 ∧ 0 < m.span / m.atom) {l l' : Nat} (h : swz m l = swz m l') : l = l' := by
  unfold swz at h
  have h1 := (swizzle_twice (l := l) hs.1 hs.2).2
  have h2 := (swizzle_twice (l := l') hs.1 hs.2).2
  rw [← h1, h, h2]
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.swz_back
#print axioms Lachesis.MegaMoe.tile_mem2
#print axioms Lachesis.MegaMoe.tile_mem4
