import Kernels.MegaMoe.LoadF

/-! # A copy into a stage fills it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A box's rows lie one after another. -/
def tight (m : Tmap) : Bool := m.axes.head?.any fun a => Nat.beq m.pad 0 && Nat.beq m.pitch ((a.box + a.step - 1) / a.step * a.stride)
theorem tight_pool (s b x : Nat) : tight (poolMap s b x) = tight (poolMap s 0 x) := rfl
theorem tight_scale (b r c x : Nat) : tight (scaleMap b r c x) = tight (scaleMap 0 r c x) := rfl
theorem tight_matrix (H : Bool) (b n : Nat) : tight (matrixMap H b n) = tight (matrixMap true 0 n) := rfl
theorem tights (H : Bool) (a : Arr → Nat) : ∀ x ∈ placed H a, tight x.2 = true := by
  have h : (placed H a).map (fun x => tight x.2) = (placed true spots).map (fun x => tight x.2) := by
    simp only [placed, List.map_append, List.map_map, nine, low, List.zipIdx, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, Function.comp_def,
      tight_pool _ (_ + _), tight_scale (_ + _), tight_scale (a _), tight_scale (spots _), tight_matrix _ (a _), tight_matrix _ (spots _)]
  have h2 : ((placed true spots).map fun x => tight x.2).all id = true := by decide +kernel
  intro x hx
  exact List.all_eq_true.1 h2 _ (by rw [← h]; exact List.mem_map.2 ⟨x, hx, rfl⟩)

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

/-- **A tile's bytes fill as many bytes from its place on as there are.** -/
theorem tile_fills {m : Tmap} (ht : tight m = true) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) (hs : sh % 128 = 0) (hn : ps.length % 128 = 0) : (∀ p ∈ ps, sh ≤ p.2 ∧ p.2 < sh + ps.length) ∧ ∀ o < ps.length, ∃ p ∈ ps, p.2 = sh + o := by
  obtain ⟨a, hhead, ht⟩ := (Option.any_eq_true _ _).1 ht
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at ht
  obtain ⟨hpad, hpitch⟩ := ht
  unfold Tmap.bytes at h
  simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  have hok : m.Ok := (guard_iff.1 hg).1
  have hat : m.span / m.atom * m.atom ≤ 128 ∧ 0 < m.span / m.atom := by
    have h := hok.1
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h <;> simp [h.1, h.2]
  have hst : 0 < a.stride := by
    have := hok.2.2.2.2
    rw [hhead] at this
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.2.2.1
  generalize hqs : List.foldr (fun a qs => List.flatMap (fun q => List.map (fun x => x :: q) (List.range ((a.box + a.step - 1) / a.step))) qs) [[]] m.axes = qs at h
  have h := Option.some.inj h
  have hN : ps.length = qs.length * a.stride := by
    rw [← h, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.length_zipIdx]
  -- the place of byte `b` of sample `i`
  have hl : ∀ i b, sh + i / ((a.box + a.step - 1) / a.step) * m.pitch + i % ((a.box + a.step - 1) / a.step) * (a.stride + m.pad) + b = sh + (i * a.stride + b) := fun i b => by
    rw [hpitch, hpad, Nat.add_zero]
    generalize (a.box + a.step - 1) / a.step = n
    have := Nat.div_add_mod i n
    calc _ = sh + ((n * (i / n) + i % n) * a.stride + b) := by ring
      _ = _ := by rw [this]
  have h' := h
  generalize hz0 : ps.length = n at hn hN ⊢
  subst h'
  constructor
  · intro p hp
    obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
    rw [List.mem_range] at h3
    have hi := List.snd_lt_of_mem_zipIdx h1
    simp only [Nat.zero_add] at hi
    simp only [hl]
    have h4 : i * a.stride + b < qs.length * a.stride := by
      have := Nat.mul_le_mul_right a.stride (show i + 1 ≤ qs.length from hi)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h5 := (swizzle_twice (l := sh + (i * a.stride + b)) hat.1 hat.2).1
    subst hN
    generalize (sh + (i * a.stride + b)) ^^^ _ = z at h5 ⊢
    generalize qs.length * a.stride = N at *
    generalize i * a.stride + b = y at *
    omega
  · intro o ho
    obtain ⟨h5, h6⟩ := swizzle_twice (l := sh + o) hat.1 hat.2
    generalize hz : (sh + o) ^^^ (sh + o) / 128 % (m.span / m.atom) * m.atom = z at h5 h6
    have h7 : sh ≤ z ∧ z < sh + n := by
      subst hN
      generalize qs.length * a.stride = N at *
      omega
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h7.1
    have hy : y / a.stride < qs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hN]; omega)
    refine ⟨_, List.mem_flatMap.2 ⟨(qs[y / a.stride], y / a.stride), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hy), List.mem_map.2 ⟨y % a.stride, List.mem_range.2 (Nat.mod_lt _ hst), rfl⟩⟩, ?_⟩
    simp only [hl]
    rw [show y / a.stride * a.stride + y % a.stride = y by rw [Nat.mul_comm]; exact Nat.div_add_mod y a.stride]
    exact h6
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.tile_fills
