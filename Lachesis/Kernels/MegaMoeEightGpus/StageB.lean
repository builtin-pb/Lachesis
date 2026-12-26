import Kernels.MegaMoeEightGpus.Host
import Kernels.MegaMoeEightGpus.Tile
import Kernels.MegaMoeEightGpus.Engine

/-!
# What a copy of a tile brings, and where

A tile's copy signals as many bytes as its map has samples, inside the tensor or not. It lays them one after another from its place on, or, through an expert's FP4 matrix, eight bytes in each sixteen (`tile_lays`). -/

namespace Lachesis.MegaMoeEightGpus
open Front

set_option maxRecDepth 100000

/-- How many samples a tile has. -/
def _root_.Lachesis.Tmap.many (m : Tmap) : Nat := (m.axes.map fun a => (a.box + a.step - 1) / a.step).prod
/-- What a map's bytes are like, but for its place: how many a sample has, how many follow it unused, whether the rows lie one after another, the unit of its swizzling, and how many samples it has. -/
def laid (m : Tmap) : Nat × Nat × Bool × Nat × Nat := match m.axes with
  | a :: _ => (a.stride, m.pad, Nat.beq m.pitch ((a.box + a.step - 1) / a.step * (a.stride + m.pad)), m.atom, m.many)
  | [] => (0, 0, false, 0, 0)

/-- Swizzling within 128 bytes undoes itself. -/
theorem swizzle_twice {l S A : Nat} (h : S * A ≤ 128) (hS : 0 < S) : ((l ^^^ l / 128 % S * A) / 128 = l / 128) ∧ (l ^^^ l / 128 % S * A) ^^^ (l ^^^ l / 128 % S * A) / 128 % S * A = l := by
  have h1 : l / 128 % S * A < 128 := by
    have := Nat.mod_lt (l / 128) hS
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0]; omega
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this h0) h
  have h2 : (l ^^^ l / 128 % S * A) / 128 = l / 128 := by
    rw [show 128 = 2 ^ 7 by decide, Nat.xor_div_two_pow, show 2 ^ 7 = 128 by decide, Nat.div_eq_of_lt h1, Nat.xor_zero]
  refine ⟨h2, ?_⟩
  rw [h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem swizzle_16 (l x : Nat) : (l ^^^ x * 16) % 16 = l % 16 := by
  rw [show 16 = 2 ^ 4 by decide, Nat.xor_mod_two_pow, Nat.mul_mod_left, Nat.xor_zero]

/-- **Where a tile's bytes lie**: with `w - s` bytes unused behind each `s`, exactly at the first `s` of each `w` from its place on. -/
theorem tile_lays {m : Tmap} {s q A n : Nat} (hm : laid m = (s, q, true, A, n)) (hq : q = 0 ∨ s + q = 16 ∧ A = 16) (h128 : n * (s + q) % 128 = 0) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) (hs : sh % 128 = 0) :
    ps.length = n * s ∧ (∀ p ∈ ps, ∃ o, p.2 = sh + o ∧ o < n * (s + q) ∧ o % (s + q) < s) ∧ ∀ o < n * (s + q), o % (s + q) < s → ∃ p ∈ ps, p.2 = sh + o := by
  unfold laid at hm
  split at hm
  swap
  · cases hm
  rename_i a as ha
  simp only [Prod.mk.injEq, Nat.beq_eq] at hm
  obtain ⟨rfl, rfl, hpitch, rfl, rfl⟩ := hm
  have hhead : m.axes.head? = some a := by rw [ha]; rfl
  unfold Tmap.bytes at h
  simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  have hok : m.Ok := by by_contra hc; simp [guard, hc] at hg
  have hat : m.span / m.atom * m.atom ≤ 128 ∧ 0 < m.span / m.atom := by
    have h := hok.1
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h <;> simp [h.1, h.2]
  have hst : 0 < a.stride := by
    have := hok.2.2.2.2
    rw [hhead] at this
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.2.2.1
  have hqn := samples_length m.axes
  generalize hqs : List.foldr (fun a qs => List.flatMap (fun q => List.map (fun x => x :: q) (List.range ((a.box + a.step - 1) / a.step))) qs) [[]] m.axes = qs at h hqn
  change qs.length = m.many at hqn
  have h := Option.some.inj h
  generalize hw : a.stride + m.pad = w at *
  have hw0 : 0 < w := by omega
  have hN : ps.length = m.many * a.stride := by
    rw [← h, List.length_flatMap, ← hqn]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.length_zipIdx]
  -- the place of byte `b` of sample `i`
  have hl : ∀ i b, sh + i / ((a.box + a.step - 1) / a.step) * m.pitch + i % ((a.box + a.step - 1) / a.step) * w + b = sh + (i * w + b) := fun i b => by
    rw [hpitch]
    generalize (a.box + a.step - 1) / a.step = n
    have := Nat.div_add_mod i n
    calc _ = sh + ((n * (i / n) + i % n) * w + b) := by ring
      _ = _ := by rw [this]
  -- swizzling keeps the place within `w` bytes, where some are unused
  have keep : ∀ l x, (l ^^^ x * m.atom) % w < a.stride ↔ l % w < a.stride := fun l x => by
    rcases hq with hq | ⟨hq, hA⟩
    · have : w = a.stride := by omega
      rw [this]; exact ⟨fun _ => Nat.mod_lt _ hst, fun _ => Nat.mod_lt _ hst⟩
    · rw [hq, hA, swizzle_16]
  have hsw : ∀ y, (sh + y) % w < a.stride ↔ y % w < a.stride := fun y => by
    rcases hq with hq | ⟨hq, -⟩
    · have : w = a.stride := by omega
      rw [this]; exact ⟨fun _ => Nat.mod_lt _ hst, fun _ => Nat.mod_lt _ hst⟩
    · rw [hq, show (sh + y) % 16 = y % 16 by omega]
  refine ⟨hN, ?_, ?_⟩
  · intro p hp
    rw [← h] at hp
    obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
    rw [List.mem_range] at h3
    have hi := List.snd_lt_of_mem_zipIdx h1
    simp only [Nat.zero_add] at hi
    simp only [hl]
    have h4 : i * w + b < m.many * w := by
      have := Nat.mul_le_mul_right w (show i + 1 ≤ m.many by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h6 : (i * w + b) % w < a.stride := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact h3
    generalize i * w + b = y at *
    have h5 := (swizzle_twice (l := sh + y) hat.1 hat.2).1
    have h7 := (keep (sh + y) ((sh + y) / 128 % (m.span / m.atom))).2 ((hsw y).2 h6)
    generalize (sh + y) ^^^ _ = z at h5 h7 ⊢
    generalize m.many * w = N at *
    obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le (show sh ≤ z by omega)
    exact ⟨o, rfl, by omega, (hsw o).1 h7⟩
  · intro o ho ho'
    obtain ⟨h5, h6⟩ := swizzle_twice (l := sh + o) hat.1 hat.2
    have h7' := (keep (sh + o) ((sh + o) / 128 % (m.span / m.atom))).2 ((hsw o).2 ho')
    generalize hz : (sh + o) ^^^ (sh + o) / 128 % (m.span / m.atom) * m.atom = z at h5 h6 h7'
    have h7 : sh ≤ z ∧ z < sh + m.many * w := by
      generalize m.many * w = N at *
      omega
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h7.1
    have h7' := (hsw y).1 h7'
    have hy : y / w < qs.length := by rw [hqn]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    refine ⟨_, by rw [← h]; exact List.mem_flatMap.2 ⟨(qs[y / w], y / w), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hy), List.mem_map.2 ⟨y % w, List.mem_range.2 h7', rfl⟩⟩, ?_⟩
    simp only [hl]
    rw [show y / w * w + y % w = y by rw [Nat.mul_comm]; exact Nat.div_add_mod y w]
    exact h6

/-! ## The maps of the launch -/

theorem laid_line (b w l s x : Nat) : laid (lineMap b w l s x) = laid (lineMap 0 w l s x) := rfl
theorem laid_scale (b l c x : Nat) : laid (scaleMap b l c x) = laid (scaleMap 0 l c x) := rfl
theorem laid_shared (b n m : Nat) : laid (sharedMap b n m) = laid (sharedMap 0 n m) := rfl
theorem laid_expert (b n m : Nat) : laid (expertMap b n m) = laid (expertMap 0 n m) := rfl
/-- Every map's place and what its bytes are like. -/
def lays : List (Nat × Nat × Nat × Bool × Nat × Nat) := (placed 0 fun _ => 0).map fun x => (x.1, laid x.2)
theorem lays_def : lays = (placed 0 fun _ => 0).map fun x => (x.1, laid x.2) := rfl
section
attribute [local irreducible] laid
theorem lays_all (b : Nat) (a : Arr → Nat) : (placed b a).map (fun x => (x.1, laid x.2)) = lays := by
  rw [lays_def]
  simp only [placed, List.map_append, List.map_map, eighteen, low, List.zipIdx, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, Function.comp_def,
    laid_line _ _ _ _ _, laid_scale _ _ _ _, laid_shared _ _ _, laid_expert _ _ _]
end
/-- The maps that the loaders name, less 2^42: with how many bytes a sample has and how many follow it unused, and how many samples a tile has. In turn: tokens and numbers between, for the four kinds; their scales; weights; theirs; and the maps of low tiles. -/
def mapsL : List (Nat × Nat × Nat × Nat) := ([1310720, 2621440, 3670016, 4980736].map (·, 1, 0, 12288)) ++ ([1572864, 2883584, 3932160, 5242880].map (·, 4, 0, 256)) ++ [(1835008, 8, 8, 1024), (3145728, 8, 8, 1024), (4194304, 1, 0, 16384), (5505024, 1, 0, 16384)] ++
  ([2097152, 3407872, 4456448, 5767168].map (·, 4, 0, 128)) ++ (List.range 4).flatMap fun t => (List.range 11).map fun q => (6029312 + 128 * (14 * t + q), 1, 0, 1024 * (q + 1))
theorem maps_laid : (mapsL.all fun (x, s, q, n) => Nat.blt x (2 ^ 24) && (Nat.beq q 0 || Nat.beq (s + q) 16) && lays.any fun y => decide (y = (2 ^ 42 + x, s, q, true, 16, n))) = true := by decide +kernel
theorem map_laid {x s q n : Nat} (h : (x, s, q, n) ∈ mapsL) (b : Nat) (a : Arr → Nat) : x < 2 ^ 24 ∧ (q = 0 ∨ s + q = 16 ∧ 16 = 16) ∧ ∃ m, (2 ^ 42 + x, m) ∈ placed b a ∧ laid m = (s, q, true, 16, n) := by
  have h1 := List.all_eq_true.1 maps_laid _ h
  simp only [Bool.and_eq_true, Bool.or_eq_true, blt_dec, decide_eq_true_eq, Nat.beq_eq] at h1
  obtain ⟨y, h2, h3⟩ := List.any_eq_true.1 h1.2
  rw [decide_eq_true_eq] at h3
  rw [← lays_all b a] at h2
  obtain ⟨⟨p, m⟩, h4, h5⟩ := List.mem_map.1 h2
  rw [h3] at h5
  simp only [Prod.mk.injEq] at h5
  exact ⟨h1.1.1, by tauto, m, h5.1 ▸ h4, by simpa using h5.2⟩
end Lachesis.MegaMoeEightGpus
