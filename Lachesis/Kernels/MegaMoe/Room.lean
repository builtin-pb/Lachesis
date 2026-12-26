import Kernels.MegaMoe.Smsp
import Kernels.MegaMoe.Ctl
import Kernels.MegaMoe.Tile
import Kernels.MegaMoe.Const
import Kernels.MegaMoe.Tasks

/-! # The maps' rooms -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-! ## Copies through a map -/

private theorem ofInt_nat' (w n : Nat) : ofInt w (n : Int) = n % 2 ^ w := by simp only [ofInt]; norm_cast

theorem ap_sub' (w x : Nat) : AluOp.apply (.sub w) [x, 0] = x % 2 ^ w := by
  have : ∀ y : Nat, AluOp.apply (.sub w) [x, y] = ofInt w ((x : Int) - (y : Int)) := fun _ => rfl
  rw [this, ← ofInt_nat']
  congr 1
theorem ap_sub (x : Nat) : AluOp.apply (.sub 64) [x, 0] = x % 2 ^ 64 := ap_sub' 64 x
theorem lt1 (w y z : Nat) : AluOp.apply (.setp .lt w false) [y, z] = if Cmp.on .lt w false y z = true then 1 else 0 := rfl
theorem lt2 (w y z : Nat) : (Cmp.on .lt w false y z = true) ↔ y % 2 ^ w < z % 2 ^ w := by
  simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
theorem lt3 (w y z : Nat) : AluOp.apply (.setp .lt w false) [y, z] = if y % 2 ^ w < z % 2 ^ w then 1 else 0 := by
  rw [lt1]; simp only [lt2]
theorem ap_lt (x : Nat) : AluOp.apply (.setp .lt 64 false) [x % 2 ^ 64, 16777216] = if x % 2 ^ 64 < 2 ^ 24 then 1 else 0 := by
  rw [lt3, Nat.mod_mod]
  have : x % 2 ^ 64 < 16777216 % 2 ^ 64 ↔ x % 2 ^ 64 < 2 ^ 24 := by omega
  simp only [this]
theorem ap_sel (x z : Nat) : AluOp.apply .selp [x, 18446744073709551615, z] = if z = 0 then 18446744073709551615 else x := rfl
theorem ap_add (x : Nat) (hx : x ≤ 2 ^ 31) : AluOp.apply (.add 64) [x, 4398046511104] = x + 2 ^ 42 := by
  have : ∀ w y : Nat, AluOp.apply (.add w) [x, y] = (x + y) % 2 ^ w := fun _ _ => rfl
  rw [this]; omega

/-- The address of a map: that of a parameter's byte, or one past them all. -/
def mapT (t : Term) : Option Nat := match strip t with
  | .ternary .selp (.binary (.add 64) (.binary (.sub 64) (.var v) (.lit 0)) (.lit 4398046511104)) (.lit 18446744073709551615) (.binary (.setp .lt 64 false) (.binary (.sub 64) (.var v') (.lit 0)) (.lit 16777216)) => bif Nat.beq v v' then some v else none
  | _ => none

/-- An address of a parameter in the generic space, or the last address of all. No tensor lies there. -/
def Off (A : Nat) : Prop := 2 ^ 42 ≤ A ∧ A ≤ 2 ^ 42 + 2 ^ 31 ∨ A = 2 ^ 64 - 1

theorem mapT_ok {t : Term} {v : Nat} (h : mapT t = some v) (ρ : Valuation) : Off (t.eval ρ) ∧ (ρ v < 2 ^ 24 → t.eval ρ = 2 ^ 42 + ρ v) := by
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
      simp only [Term.eval, ap_sub, ap_lt, ap_sel]
      have hx := Nat.mod_lt (ρ v) (show 0 < 2 ^ 64 by decide)
      by_cases h1 : ρ v % 2 ^ 64 < 2 ^ 24
      · simp only [h1, ite_true, Nat.one_ne_zero, ite_false]
        rw [ap_add _ (by omega)]
        exact ⟨.inl ⟨by omega, by omega⟩, fun h2 => by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · simp only [h1, ite_false, ite_true]
        exact ⟨.inr rfl, fun h2 => by omega⟩
  · cases h

theorem noglobal (h : Setup k d C) {t : Thread k} {A : Nat} (h1 : Off A) {al n : Nat} (hn : 0 < n) {l : List Loc} : (env k d t).bytes (.sp .global) al n A ≠ some l := by
  intro hb
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, hg, -⟩ := hb
  obtain ⟨l0, hl⟩ := Option.isSome_iff_exists.1 (guard_iff.1 hg)
  rw [h.global] at hl
  obtain ⟨i, B, hB, h3, h4, -⟩ := allocLoc_byte hl
  have ht := congrArg (·[i]?) h.host.tensors
  simp only [List.getElem?_map, hB, Option.map_some] at ht
  have key : ∀ x : Arr, x.nth = i → B.size = x.size k → False := fun x hx hs => by
    have := h.host.clear x
    have ha : x.addr k = B.base := by unfold Arr.addr; rw [hx, hB]; rfl
    have h64 := h.admits.below B (List.mem_of_getElem? hB)
    rw [ha, ← hs] at this; unfold Off at h1; omega
  match i, ht with
  | 0, ht => exact key .buffer rfl (Option.some.inj ht)
  | 1, ht => exact key .output rfl (Option.some.inj ht)
  | 2, ht => exact key .first rfl (Option.some.inj ht)
  | 3, ht => exact key .firstScale rfl (Option.some.inj ht)
  | 4, ht => exact key .second rfl (Option.some.inj ht)
  | 5, ht => exact key .secondScale rfl (Option.some.inj ht)
  | _ + 6, ht => cases ht

theorem tmap_placed (h : Setup k d C) {t : Thread k} {n : Nat} {m : Tmap} (hm : (env k d t).tmap n = some m) : (n, m) ∈ placed C.halves (Arr.addr k) := by
  change k.maps.lookup n = some m at hm
  refine h.host.maps.mem_iff.1 ?_
  generalize k.maps = l at hm
  induction l with
  | nil => cases hm
  | cons a l ih =>
    obtain ⟨x, y⟩ := a
    rw [List.lookup_cons] at hm
    split at hm
    · rename_i he; cases hm; rw [beq_iff_eq] at he; rw [he]; exact .head _
    · exact .tail _ (ih hm)

def rooms : List (Nat × Nat) := ((([15360, 1024, 16384, 512, 2560, 15360, 1024, 16384, 512, 15360, 1024, 16384, 512, 2560, 15360, 1024, 16384, 512] : List Nat).zipIdx 4).map fun (r, i) => (place i, r)) ++ (List.range 2).flatMap fun t => (List.range 14).map fun q => (place 22 + 128 * (14 * t + q), 1024 * (q + 1))
theorem placed_room {H : Bool} {a : Arr → Nat} {x : Nat × Tmap} (h : x ∈ placed H a) : x.2.room ≤ 16384 ∧
    (x.1 = place 5 ∨ x.1 = place 10 ∨ x.1 = place 14 ∨ x.1 = place 19 → x.2.room = 1024) ∧ (x.1 = place 7 ∨ x.1 = place 12 ∨ x.1 = place 16 ∨ x.1 = place 21 → x.2.room = 512) := by
  have e : ((placed H a).map (fun x => (x.1, x.2.room))).all (fun x => Nat.ble x.2 16384 && (!(Nat.beq x.1 (place 5) || Nat.beq x.1 (place 10) || Nat.beq x.1 (place 14) || Nat.beq x.1 (place 19)) || Nat.beq x.2 1024) && (!(Nat.beq x.1 (place 7) || Nat.beq x.1 (place 12) || Nat.beq x.1 (place 16) || Nat.beq x.1 (place 21)) || Nat.beq x.2 512)) = true := by
    have : (placed H a).map (fun x => (x.1, x.2.room)) = rooms := by
      simp only [placed, List.map_append, List.map_map, nine, low, List.zipIdx, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, Function.comp_def]
      simp [Tmap.room, Tmap.pitch, poolMap, scaleMap, matrixMap, rooms, List.zipIdx, List.range, List.range.loop]
    rw [this]; decide +kernel
  have := List.all_eq_true.1 e _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.room)) h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ble_dec, beq_dec, decide_eq_true_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨h1, fun h => h2.resolve_left fun h4 => by tauto, fun h => h3.resolve_left fun h4 => by tauto⟩

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.placed_room
