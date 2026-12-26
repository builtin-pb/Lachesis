import Kernels.MegaMoeEightGpus.Contract

/-! # Which byte of a tensor each byte of a tile is -/

namespace Lachesis.MegaMoeEightGpus
open Front

set_option maxRecDepth 100000

/-- Where a tile's byte `l` is put: its row's 16 bytes exchanged. -/
def swz (m : Tmap) (l : Nat) : Nat := l ^^^ l / 128 % (m.span / m.atom) * m.atom
/-- A box's rows lie one after another, the padding with them. -/
def snug (m : Tmap) : Bool := m.axes.head?.any fun a => Nat.beq m.pitch ((a.box + a.step - 1) / a.step * (a.stride + m.pad))

/-- **A tile's bytes**, one by one: of the sample with the offsets `q`, its byte `b`. -/
theorem tile_mem {m : Tmap} (ht : snug m = true) {a0 : Axis} {as : List Axis} (ha : m.axes = a0 :: as) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) :
    ∃ (q : List Nat) (i b : Nat), (m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]])[i]? = some q ∧ b < a0.stride ∧ p.2 = swz m (sh + (i * (a0.stride + m.pad) + b)) ∧
      p.1 = (if ((((cs.modifyHead (· / (m.pack : Int))).zip m.axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)).all (fun (x, a) => 0 ≤ x ∧ x < a.size) then some (m.base + ((((cs.modifyHead (· / (m.pack : Int))).zip m.axes).zip q |>.map fun ((c, a), j) => (c + (j * a.step : Nat), a)).map fun (x, a) => x.toNat * a.stride).sum) else none).map (· + b) := by
  obtain ⟨a, hhead, ht⟩ := (Option.any_eq_true _ _).1 ht
  rw [Nat.beq_eq] at ht
  obtain rfl : a0 = a := by rw [ha] at hhead; exact Option.some.inj hhead
  unfold Tmap.bytes at h
  simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  have h := Option.some.inj h
  rw [← h] at hm
  obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hm
  obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
  refine ⟨q, i, b, (List.mk_mem_zipIdx_iff_getElem?.1 h1), List.mem_range.1 h3, ?_, rfl⟩
  unfold swz
  have : sh + i / ((a0.box + a0.step - 1) / a0.step) * m.pitch + i % ((a0.box + a0.step - 1) / a0.step) * (a0.stride + m.pad) + b = sh + (i * (a0.stride + m.pad) + b) := by
    rw [ht]
    generalize (a0.box + a0.step - 1) / a0.step = n
    generalize a0.stride + m.pad = w
    have := Nat.div_add_mod i n
    calc _ = sh + ((n * (i / n) + i % n) * w + b) := by ring
      _ = _ := by rw [this]
  simp only [this]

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
theorem tile_mem2 {m : Tmap} (ht : snug m = true) {a0 a1 : Axis} (ha : m.axes = [a0, a1]) (h0 : a0.step = 1) (h1 : a1.step = 1) (hp : m.pack = 1 ∧ m.pad = 0) {c0 c1 sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes [(c0 : Int), (c1 : Int)] sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) (hi0 : c0 + a0.box ≤ a0.size) (hi1 : c1 + a1.box ≤ a1.size) :
    ∃ x < a0.box, ∃ y < a1.box, ∃ b < a0.stride, p.2 = swz m (sh + ((y * a0.box + x) * a0.stride + b)) ∧ p.1 = some (m.base + ((c0 + x) * a0.stride + (c1 + y) * a1.stride) + b) := by
  obtain ⟨q, i, b, g1, g2, g3, g4⟩ := tile_mem ht ha h hm
  rw [ha] at g1 g4
  rw [hp.2, Nat.add_zero] at g3
  simp only [List.foldr_cons, List.foldr_nil, h0, h1, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map] at g1
  obtain ⟨y, hy, x, hx, rfl, rfl⟩ := box_two (tl := []) (by simpa using g1)
  refine ⟨x, hx, y, hy, b, g2, g3, ?_⟩
  rw [g4, ite_eq_left]
  · simp only [hp.1, List.modifyHead_cons, Nat.cast_one, Int.ediv_one, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, Nat.mul_one, Option.map_some]
    congr 1
  · simp only [hp.1, List.modifyHead_cons, Nat.cast_one, Int.ediv_one, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, h0, h1, Nat.mul_one, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **A tile of a matrix in halves**: rows of one half of one matrix, from a whole number `c0` of packs on. -/
theorem tile_mem4 {m : Tmap} (ht : snug m = true) {a0 a1 a2 a3 : Axis} (ha : m.axes = [a0, a1, a2, a3]) (h0 : a0.step = 1) (h1 : a1.step = 1) (h2 : a2.step = 1 ∧ a2.box = 1) (h3 : a3.step = 1 ∧ a3.box = 1) (hp : 0 < m.pack) {c c0 c1 c2 c3 sh : Nat} (hc : c = c0 * m.pack) {ps : List (Option Nat × Nat)}
    (h : m.bytes [(c : Int), (c1 : Int), (c2 : Int), (c3 : Int)] sh = some ps) {p : Option Nat × Nat} (hm : p ∈ ps) (hi0 : c0 + a0.box ≤ a0.size) (hi1 : c1 + a1.box ≤ a1.size) (hi2 : c2 < a2.size) (hi3 : c3 < a3.size) :
    ∃ x < a0.box, ∃ y < a1.box, ∃ b < a0.stride, p.2 = swz m (sh + ((y * a0.box + x) * (a0.stride + m.pad) + b)) ∧ p.1 = some (m.base + ((c0 + x) * a0.stride + ((c1 + y) * a1.stride + (c2 * a2.stride + c3 * a3.stride))) + b) := by
  obtain ⟨q, i, b, g1, g2, g3, g4⟩ := tile_mem ht ha h hm
  have e0 : (c : Int) / (m.pack : Int) = (c0 : Int) := by rw [hc, Nat.cast_mul]; exact Int.mul_ediv_cancel _ (by omega)
  rw [ha] at g1 g4
  simp only [List.foldr_cons, List.foldr_nil, h0, h1, h2.1, h2.2, h3.1, h3.2, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.range_one, List.map_cons, List.map_nil] at g1
  obtain ⟨y, hy, x, hx, rfl, rfl⟩ := box_two (tl := [0, 0]) (by simpa using g1)
  refine ⟨x, hx, y, hy, b, g2, g3, ?_⟩
  rw [g4, ite_eq_left]
  · simp only [List.modifyHead_cons, e0, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2.1, h3.1, Nat.mul_one, Nat.cast_zero, add_zero, Option.map_some]
    congr 1
  · simp only [List.modifyHead_cons, e0, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, h0, h1, h2.1, h3.1, Nat.mul_one, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-! ## The exchange -/

theorem swizzle_back {l S A : Nat} (h : S * A ≤ 128) (hS : 0 < S) : (l ^^^ l / 128 % S * A) ^^^ (l ^^^ l / 128 % S * A) / 128 % S * A = l := by
  have h1 : l / 128 % S * A < 128 := by
    have := Nat.mod_lt (l / 128) hS
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0]; omega
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this h0) h
  have h2 : (l ^^^ l / 128 % S * A) / 128 = l / 128 := by
    rw [show 128 = 2 ^ 7 by decide, Nat.xor_div_two_pow, show 2 ^ 7 = 128 by decide, Nat.div_eq_of_lt h1, Nat.xor_zero]
  rw [h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
/-- What a place in a stage says of the tile's byte: the exchange undone. -/
theorem swz_back {m : Tmap} (hs : m.span / m.atom * m.atom ≤ 128 ∧ 0 < m.span / m.atom) {l l' : Nat} (h : swz m l = swz m l') : l = l' := by
  unfold swz at h
  rw [← swizzle_back (l := l) hs.1 hs.2, h, swizzle_back (l := l') hs.1 hs.2]

/-- Where byte `z` of row `m` of a tile stands among the tile's bytes: its 16 bytes are exchanged by the row's number. -/
def swung (m z : Nat) : Nat := 128 * m + (z ^^^ (16 * (m % 8)))
theorem xor_row {K v t : Nat} (hv : v < 128) (ht : t < 128) : (128 * K + v) ^^^ t = 128 * K + (v ^^^ t) := by
  have h2 : v ^^^ t < 128 := Nat.xor_lt_two_pow (n := 7) hv ht
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, show 128 = 2 ^ 7 from rfl, Nat.testBit_two_pow_mul_add _ hv, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hi : i < 7
  · simp [hi]
  · have : t.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ i by omega)))
    simp [hi, this]
/-- Byte `z` of a tile's row `R` stands at `swung R z`. -/
theorem swz_swung {m : Tmap} (hs : m.span = 128 ∧ m.atom = 16) {sh R z : Nat} (h : sh % 1024 = 0) (hz : z < 128) : swz m (sh + (128 * R + z)) = sh + swung R z := by
  unfold swz swung
  rw [hs.1, hs.2]
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have h1 : (1024 * K + (128 * R + z)) / 128 % (128 / 16) = R % 8 := by omega
  have h3 : R % 8 * 16 < 128 := by omega
  rw [h1, show 1024 * K + (128 * R + z) = 128 * (8 * K + R) + z by omega, xor_row hz h3, Nat.mul_comm 16]
  omega
theorem swung_lt {R z : Nat} (hz : z < 128) : 128 * R ≤ swung R z ∧ swung R z < 128 * R + 128 := by
  unfold swung
  have : z ^^^ (16 * (R % 8)) < 128 := Nat.xor_lt_two_pow (n := 7) hz (by omega)
  omega
theorem swz_flat {m : Tmap} (hs : m.span = 16 ∧ m.atom = 16) (l : Nat) : swz m l = l := by unfold swz; rw [hs.1, hs.2]; simp [Nat.mod_one]

/-! ## The maps of the claim -/

theorem snugs : snug (lineMap 0 0 0 128 0) = true ∧ snug (scaleMap 0 0 0 256) = true ∧ snug (scaleMap 0 0 0 128) = true ∧ snug (sharedMap 0 0 0) = true ∧ snug (expertMap 0 0 0) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
