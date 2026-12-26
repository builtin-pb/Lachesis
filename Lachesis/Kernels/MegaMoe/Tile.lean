import Proofs.Kit.TensorRows
import Mathlib.Data.Nat.Bitwise

/-! # Where a tile's bytes lie in shared memory: one after another, whatever the swizzle -/

namespace Lachesis.MegaMoe

theorem xor_near {l x : Nat} (hx : x < 128) : l / 128 * 128 ≤ l ^^^ x ∧ l ^^^ x < l / 128 * 128 + 128 := by
  have h : (l ^^^ x) / 2 ^ 7 = l / 2 ^ 7 := by rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show x < 2 ^ 7 from hx), Nat.xor_zero]
  rw [show (2 : Nat) ^ 7 = 128 by rfl] at h
  omega

theorem samples_length (as : List Axis) : (as.foldr (fun (a : Axis) qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [([] : List Nat)]).length = (as.map fun a => (a.box + a.step - 1) / a.step).prod := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons, List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.map_cons, List.prod_cons, ih]
    exact Nat.mul_comm ..

/-- The bytes that a tile takes, up to a whole number of 128. -/
def _root_.Lachesis.Tmap.room (m : Tmap) : Nat := 128 * (((m.axes.tail.map fun a => (a.box + a.step - 1) / a.step).prod * m.pitch + 127) / 128)

/-- **A tile's bytes lie in its room.** -/
theorem tile_room {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) (hs : sh % 128 = 0) : ∀ p ∈ ps, sh ≤ p.2 ∧ p.2 < sh + m.room := by
  unfold Tmap.bytes at h
  cases ha : m.axes with
  | nil => simp [ha] at h
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    have hok : m.Ok := by
      unfold guard at hg
      split at hg
      · rename_i h; exact h.1
      · contradiction
    cases h
    intro p hp
    obtain ⟨⟨q, i⟩, h1, h2⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, h3, rfl⟩ := List.mem_map.1 h2
    rw [List.mem_range] at h3
    have hi := List.snd_lt_of_mem_zipIdx h1
    simp only [Nat.zero_add] at hi
    rw [samples_length, ha, List.map_cons, List.prod_cons] at hi
    have hat : m.span / m.atom * m.atom ≤ 128 ∧ 0 < m.span / m.atom := by
      have h := hok.1
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with h | h | h | h | h <;> simp [h.1, h.2]
    have hn : 0 < (a.box + a.step - 1) / a.step := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi; omega
    have h4 := Nat.div_lt_of_lt_mul hi
    have h5 := Nat.mod_lt i hn
    have hp : (a.box + a.step - 1) / a.step * (a.stride + m.pad) ≤ m.pitch := by
      unfold Tmap.pitch; rw [hhead]; exact Nat.le_max_left ..
    unfold Tmap.room
    rw [ha, List.tail_cons]
    generalize (axes.map fun a => (a.box + a.step - 1) / a.step).prod = N at *
    generalize (a.box + a.step - 1) / a.step = n at *
    generalize m.pitch = P at *
    generalize i / n = y at *
    generalize i % n = x at *
    have h6 := Nat.mul_le_mul_right P (show y + 1 ≤ N from h4)
    have h7 := Nat.mul_le_mul_right (a.stride + m.pad) (show x + 1 ≤ n from h5)
    rw [Nat.add_mul, Nat.one_mul] at h6 h7
    obtain ⟨l, hl⟩ : ∃ l, l = sh + y * P + x * (a.stride + m.pad) + b := ⟨_, rfl⟩
    simp only [← hl]
    have h8 : l / 128 % (m.span / m.atom) * m.atom < 128 := by
      have := Nat.mod_lt (l / 128) hat.2
      rcases Nat.eq_zero_or_pos m.atom with h0 | h0
      · rw [h0]; omega
      · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this h0) hat.1
    have h9 := xor_near (l := l) h8
    omega
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.tile_room
