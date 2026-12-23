import Proofs.Kit.TensorSeparation
import Front.Kernel

/-! # The shared bytes and credit of a tile of packed 128-byte rows -/

namespace Lachesis.Tmap

/-- A tensor in an allocation at `Tmap.align` is in it at 16. -/
theorem allocated {m : Tmap} {ℓ : Front.KLaunch} (h : (ℓ.allocLoc m.align m.base).isSome) :
    (ℓ.allocLoc 16 m.base).isSome := by
  unfold Front.KLaunch.allocLoc at h ⊢
  split at h
  · rw [ite_eq_left (sixteen ‹_›)]; exact h
  · cases h

/-- The pitch of a map whose axis 0 is `a`. -/
theorem pitch_head {m : Tmap} {a : Axis} (ha : m.axes.head? = some a) :
    m.pitch = max ((a.box + a.step - 1) / a.step * (a.stride + m.pad)) m.span := by
  simp [Tmap.pitch, ha]

private theorem samples_eq_box {a : Axis} (h : a.step = 1) :
    (a.box + a.step - 1) / a.step = a.box := by
  simp [h]

private theorem coordinates_length (axes : List Axis) (hu : ∀ a ∈ axes, a.step = 1) :
    (axes.foldr (fun a qs => qs.flatMap fun q =>
      (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]).length =
      (axes.map Axis.box).prod := by
  induction axes with
  | nil => rfl
  | cons a axes ih =>
    have ht := ih fun b hb => hu b (List.mem_cons_of_mem a hb)
    simp only [List.foldr_cons, List.length_flatMap, List.length_map, List.length_range,
      samples_eq_box (hu a List.mem_cons_self), List.map_const', List.sum_replicate_nat,
      ht, List.map_cons, List.prod_cons, Nat.mul_comm]

theorem flatMap_range_mul (n w : Nat) :
    ((List.range n).flatMap fun i => (List.range w).map (i * w + ·)) = List.range (n * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul, List.range_add]

private theorem xor_rows_perm (mask : Nat → Nat) {sh : Nat} (rows : Nat)
    (hmask : ∀ i, mask i < 128) (hs : sh % 128 = 0) :
    (((List.range (128 * rows)).map (sh + ·)).map (fun x => x ^^^ mask (x / 128))).Perm
      ((List.range (128 * rows)).map (sh + ·)) := by
  let swizzle (x : Nat) := x ^^^ mask (x / 128)
  let bytes := (List.range (128 * rows)).map (sh + ·)
  change (bytes.map swizzle).Perm bytes
  have hrow (x : Nat) : swizzle x / 128 = x / 128 := by
    change (x ^^^ mask (x / 128)) / 2 ^ 7 = x / 2 ^ 7
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (hmask _), Nat.xor_zero]
  have hinv : Function.Involutive swizzle := by
    intro x
    change swizzle x ^^^ mask (swizzle x / 128) = x
    rw [hrow]
    exact Nat.xor_xor_cancel_right x _
  have hn : bytes.Nodup := List.nodup_range.map fun _ _ h => Nat.add_left_cancel h
  have hmem (x : Nat) : x ∈ bytes ↔ sh ≤ x ∧ x < sh + 128 * rows := by
    simp only [bytes, ← List.range'_eq_map_range, List.mem_range'_1]
  have hclosed (x : Nat) : swizzle x ∈ bytes ↔ x ∈ bytes := by
    rw [hmem, hmem]
    have := hrow x
    omega
  apply (List.perm_ext_iff_of_nodup (hn.map hinv.injective) hn).2
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hclosed y).2 hy
  · intro hx
    exact ⟨swizzle x, (hclosed x).2 hx, hinv x⟩

/-- On an aligned whole row each swizzle is a permutation. The shared side of the nominal box, including its zero fill, has no holes or repeated bytes. -/
theorem packed_rows {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (hb : m.bytes cs sh = some ps) (hs : sh % 128 = 0)
    (hw : ∀ a ∈ m.axes.head?, a.box * a.stride = 128)
    (hu : ∀ a ∈ m.axes, a.step = 1) :
    (ps.map Prod.snd).Perm ((List.range (128 * (m.axes.tail.map Axis.box).prod)).map (sh + ·)) := by
  unfold Tmap.bytes at hb
  cases ha : m.axes with
  | nil => simp [ha] at hb
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    have hwidth := hw a (by simp [hhead])
    have hstep := samples_eq_box (hu a (by simp [ha]))
    simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hb
    obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨_, hg, hp⟩ := Option.bind_eq_some_iff.mp hb
    have hok : m.Ok := by
      unfold guard at hg
      split at hg
      · rename_i h
        exact h.1
      · contradiction
    have hpad := hok.unpadded hhead (by omega)
    have ⟨hspan, hdiv⟩ : m.span ≤ 128 ∧ 0 < m.span / m.atom := by
      have h := hok.1
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with h | h | h | h | h <;> simp [h.1, h.2]
    have hpitch : m.pitch = 128 := by
      rw [pitch_head hhead, hstep, hpad, Nat.add_zero, hwidth]
      exact Nat.max_eq_left hspan
    have hlinear (i b : Nat) : sh + i / a.box * 128 + i % a.box * a.stride + b =
        sh + (i * a.stride + b) := by
      have h := congrArg (fun n => sh + n * a.stride + b) (Nat.div_add_mod' i a.box)
      simpa only [Nat.add_mul, Nat.mul_assoc, hwidth, Nat.add_assoc] using h
    let qs := m.axes.foldr (fun a qs => qs.flatMap fun q =>
      (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]
    let offsets (i : Nat) := (List.range a.stride).map (i * a.stride + ·)
    let mask (i : Nat) := i % (m.span / m.atom) * m.atom
    let shared (b : Nat) := (sh + b) ^^^ mask ((sh + b) / 128)
    have hbytes : ps.map Prod.snd = ((qs.zipIdx.map Prod.snd).flatMap offsets).map shared := by
      rw [← Option.some.inj hp]
      simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
        hstep, hwidth, hpitch, hpad, Nat.add_zero, hlinear, qs, offsets, shared, mask]
    have hcount : qs.length * a.stride = 128 * (axes.map Axis.box).prod := by
      rw [coordinates_length _ hu, ha, List.map_cons, List.prod_cons,
        Nat.mul_right_comm, hwidth]
    have hatom : 0 < m.atom := Nat.pos_of_ne_zero fun h => by simp [h] at hdiv
    have hmask (i : Nat) : mask i < 128 := calc
      _ < m.span / m.atom * m.atom := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hdiv) hatom
      _ ≤ m.span := Nat.div_mul_le_self _ _
      _ ≤ 128 := hspan
    rw [hbytes, List.zipIdx_map_snd, ← List.range_eq_range', flatMap_range_mul,
      hcount, List.tail_cons]
    simpa only [List.map_map, Function.comp_def] using xor_rows_perm mask _ hmask hs

end Lachesis.Tmap
