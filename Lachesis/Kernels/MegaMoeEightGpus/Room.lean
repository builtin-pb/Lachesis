import Kernels.MegaMoeEightGpus.Tile
import Kernels.MegaMoeEightGpus.Loop
import Kernels.MegaMoeEightGpus.Host
import Kernels.MegaMoeEightGpus.Ops

/-! # The maps' rooms

A copy through a map writes no more than its box. The maps lie in the window of the parameters, or where `cvta` puts what is no parameter's, at the last address: nothing of global memory is there. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

set_option maxRecDepth 100000

variable {k : Job} {C : Calls}

/-- The address of a map: that of a parameter's byte, or the last one. -/
def mapT (t : Term) : Option Nat := match strip t with
  | .ternary .selp (.binary (.add 64) (.binary (.sub 64) (.var v) (.lit 0)) (.lit 4398046511104)) (.lit 18446744073709551615) (.binary (.setp .lt 64 false) (.binary (.sub 64) (.var v') (.lit 0)) (.lit 16777216)) => bif Nat.beq v v' then some v else none
  | _ => none

/-- Where such an address may be. -/
def MapAddr (A : Nat) : Prop := 2 ^ 42 ≤ A ∧ A < 2 ^ 42 + 2 ^ 24 ∨ A = 2 ^ 64 - 1

theorem cvta_nat (y : Nat) (hy : y < 2 ^ 64) : (if (if y < 16777216 then 1 else 0) = 0 then 18446744073709551615 else (y + 4398046511104) % 2 ^ 64) = if y < 2 ^ 24 then 2 ^ 42 + y else 2 ^ 64 - 1 := by
  by_cases h : y < 16777216
  · rw [ite_eq_left h, ite_eq_right Nat.one_ne_zero, ite_eq_left (show y < 2 ^ 24 from h)]; omega
  · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right (show ¬y < 2 ^ 24 from h)]; decide
theorem ap_cvta (x : Nat) : AluOp.apply .selp [AluOp.apply (.add 64) [AluOp.apply (.sub 64) [x, 0], 4398046511104], 18446744073709551615, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [x, 0], 16777216]] = if x % 2 ^ 64 < 2 ^ 24 then 2 ^ 42 + x % 2 ^ 64 else 2 ^ 64 - 1 := by
  rw [op_sub 64 x 0 (Nat.zero_le _), Nat.sub_zero, op_add, op_lt, op_sel, Nat.mod_mod, Nat.mod_eq_of_lt (show 16777216 < 2 ^ 64 by decide)]
  have hx := Nat.mod_lt x (show 0 < 2 ^ 64 by decide)
  generalize x % 2 ^ 64 = y at hx
  exact cvta_nat y hx

theorem mapT_ok {t : Term} {v : Nat} (h : mapT t = some v) (ρ : Valuation) : MapAddr (t.eval ρ) ∧ (ρ v < 2 ^ 24 → t.eval ρ = 2 ^ 42 + ρ v) := by
  rw [← strip_eval]
  unfold mapT at h
  split at h
  · rename_i v0 v' heq
    rw [heq]
    cases hv : Nat.beq v0 v' with
    | false => rw [hv] at h; cases h
    | true =>
      rw [hv] at h; cases h
      obtain rfl := Nat.beq_eq.symm ▸ hv
      simp only [Term.eval, ap_cvta]
      refine ⟨?_, fun h => by rw [ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]⟩
      split
      · exact .inl (by omega)
      · exact .inr rfl
  · cases h

/-- **Nothing of global memory lies at a map's address.** -/
theorem noglobal (h : Setup k C) {t : Thread k} {A : Nat} (hA : MapAddr A) {al n : Nat} (hn : 0 < n) {l : List Loc} : (env k t).bytes (.sp .global) al n A ≠ some l := by
  intro hb
  replace hb := (Option.bind_eq_some_iff.1 hb).choose_spec.2
  obtain ⟨l0, hb⟩ : ∃ l0, (env k t).locate (.sp .global) 1 (A + 0) = some l0 := by
    have h1 := (Front.mapM_getElem? hb).2 0
    rw [List.getElem?_range hn, Option.bind_some] at h1
    have h2 := (Front.mapM_getElem? hb).1
    rw [List.length_range] at h2
    have h3 : 0 < l.length := by omega
    exact ⟨_, h1.trans (List.getElem?_eq_getElem h3)⟩
  rw [h.global] at hb
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨i, B, hB, h3, h4, -⟩ := allocLoc_byte hp
  have hm := List.mem_of_getElem? hB
  rcases hA with hA | hA
  · have := h.admits.windows B hm .param _ _ rfl
    have e1 : paramGeneric = 2 ^ 42 := rfl
    have e2 : slotSpace = 2 ^ 24 := rfl
    omega
  · have := h.admits.below B hm; omega

/-- A map that the launch has is the host's. -/
theorem tmap_placed (h : Setup k C) {t : Thread k} {n : Nat} {m : Tmap} (hm : (env k t).tmap n = some m) : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g) := by
  rw [env_tmap] at hm
  change k.ℓ.maps.lookup n = some m at hm
  refine h.host.maps.mem_iff.1 ?_
  generalize k.ℓ.maps = l at hm
  induction l with
  | nil => cases hm
  | cons a l ih =>
    obtain ⟨x, y⟩ := a
    rw [List.lookup_cons] at hm
    split at hm
    · rename_i he; cases hm; rw [beq_iff_eq] at he; rw [he]; exact .head _
    · exact .tail _ (ih hm)

theorem line_room (b w l s x : Nat) : (lineMap b w l s x).room = 128 * ((x * s + 127) / 128) := by simp [Tmap.room, Tmap.pitch, lineMap]
theorem scale_room (b l c x : Nat) : (scaleMap b l c x).room = 128 * ((max (x * 4) 16 + 127) / 128) := by simp [Tmap.room, Tmap.pitch, scaleMap]
theorem shared_room (b n m : Nat) : (sharedMap b n m).room = 16384 := by simp [Tmap.room, Tmap.pitch, sharedMap]
theorem expert_room (b n m : Nat) : (expertMap b n m).room = 16384 := by simp [Tmap.room, Tmap.pitch, expertMap]
/-- The bytes that each map's box takes in shared memory. -/
theorem rooms (b : Nat) (a : Arr → Nat) : (eighteen b a).map Tmap.room = [12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512, 12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512] := by
  simp only [eighteen, List.map_cons, List.map_nil, line_room, scale_room, shared_room, expert_room]; decide

theorem room_at : ∀ j < 18, ∀ r, ([12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512, 12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512] : List Nat)[j]? = some r → r ≤ 16384 ∧ (j = 1 ∨ j = 6 ∨ j = 10 ∨ j = 15 → r = 1024) ∧ (j = 3 ∨ j = 8 ∨ j = 12 ∨ j = 17 → r = 512) := by
  intro j hj r hr
  have : ∀ j < 18, ∀ r ∈ ([12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512, 12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512] : List Nat)[j]?, r ≤ 16384 ∧ (j = 1 ∨ j = 6 ∨ j = 10 ∨ j = 15 → r = 1024) ∧ (j = 3 ∨ j = 8 ∨ j = 12 ∨ j = 17 → r = 512) := by decide
  exact this j hj r hr
theorem place_eq (i : Nat) : place i = 4398046511104 + 262144 * (i + 1) := rfl
theorem low_mem {b : Nat} {x : Nat × Tmap} (h : x ∈ low b) : ∃ o w l q, q < 11 ∧ x.2 = lineMap o w l 128 (8 * (q + 1)) := by
  obtain ⟨⟨⟨x1, x2, x3⟩, t⟩, -, hq⟩ := List.mem_flatMap.1 h
  dsimp only at hq
  obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
  exact ⟨_, _, _, q, List.mem_range.1 hq', rfl⟩

theorem placed_cases {b : Nat} {a : Arr → Nat} {x : Nat × Tmap} (h : x ∈ placed b a) : (∃ j < 18, ∃ r, ([12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512, 12288, 1024, 16384, 512, 2048, 12288, 1024, 16384, 512] : List Nat)[j]? = some r ∧ x.1 = place (j + 4) ∧ x.2.room = r) ∨ ∃ o q, q < 11 ∧ x.1 = place 22 + o ∧ x.2.room = 1024 * (q + 1) := by
  unfold placed at h
  rw [List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨⟨m, i⟩, hm, h⟩ | ⟨⟨o, m⟩, hm, h⟩
  · obtain ⟨h1, h2⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.1 hm
    have h3 : ((eighteen b a).map Tmap.room)[i - 4]? = some m.room := by rw [List.getElem?_map, h2]; rfl
    rw [rooms] at h3
    refine .inl ⟨i - 4, (List.getElem?_eq_some_iff.1 h3).1, _, h3, ?_, by rw [← h]⟩
    rw [← h, show i - 4 + 4 = i by dsimp only at h1; omega]
  · obtain ⟨_, _, _, q, hq, h1⟩ := low_mem hm
    refine .inr ⟨o, q, hq, by rw [← h], ?_⟩
    rw [← h]
    change m.room = _
    rw [show m = _ from h1, line_room]
    omega

/-- A copy writes at most 16384 bytes; the scales' four maps on each side fewer. -/
theorem placed_room {b : Nat} {a : Arr → Nat} {x : Nat × Tmap} (h : x ∈ placed b a) : x.2.room ≤ 16384 ∧
    (x.1 = place 5 ∨ x.1 = place 10 ∨ x.1 = place 14 ∨ x.1 = place 19 → x.2.room = 1024) ∧ (x.1 = place 7 ∨ x.1 = place 12 ∨ x.1 = place 16 ∨ x.1 = place 21 → x.2.room = 512) := by
  obtain ⟨B, pl⟩ : ∃ B, ∀ i, place i = B + 262144 * (i + 1) := ⟨_, place_eq⟩
  generalize hr : x.2.room = r
  generalize hx : x.1 = y
  rcases placed_cases h with ⟨j, hj, r', h1, h2, h3⟩ | ⟨o, q, hq, h2, h3⟩ <;> rw [pl] at h2
  · obtain ⟨h4, h5, h6⟩ := room_at j hj _ h1
    rw [hr] at h3; subst h3
    simp only [pl]
    exact ⟨h4, fun h => h5 (by omega), fun h => h6 (by omega)⟩
  · simp only [pl]
    exact ⟨by omega, fun h => by omega, fun h => by omega⟩

end Lachesis.MegaMoeEightGpus
