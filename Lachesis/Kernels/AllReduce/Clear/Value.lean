import Kernels.AllReduce.Clear.Part

/-! # A clear loop with the expected turn words -/

namespace Lachesis.AllReduce.Clear
open Front

structure Lane.Given (L : Lane) (j : Nat) : Prop where
  row : L.C.rows[j]? = some L.n
  first : ∀ k < 4, L.w.first.get k = ((words (L.C.prior j)).getD k 0)%2^32
  lengths : ∀ k < 2, L.w.lengths.get k = ((words (L.C.prior j)).getD (4+k) 0)%2^32

namespace Lane.Given
variable {S : Launches} {ds : List KDecoded} {L : Lane} {j : Nat} {p : Bool}
  (given : L.Given j) (hc : Contract L.C S ds)
include given

theorem valid : j ≤ L.C.rows.length := (List.getElem?_eq_some_iff.mp given.row).1.le

include hc

theorem parts : L.parts = (L.C.prior j).parts := by
  have h : L.w.first.get 3 = (L.C.prior j).parts % 2^32 := given.first _ (by decide : 3 < 4)
  have := hc.prior_parts_le j
  rw [Lane.parts,h,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

theorem count (active : p.toNat < (L.C.prior j).parts) :
    L.count p = ((L.C.prior j).due p.toNat + 15)/16 := by
  have bound := (hc.prior_due_le given.valid active).2.trans (Nat.div_le_self _ _)
  have := hc.room.2.2
  have len : L.w.lengths.get p.toNat = (L.C.prior j).due p.toNat % 2^32 := by
    cases p
    · exact given.lengths 0 (by decide)
    · exact given.lengths 1 (by decide)
  rw [Lane.count, given.parts hc, ite_eq_left active, Lane.due, len, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega)]

theorem active (pos : 0 < L.count p) : p.toNat < (L.C.prior j).parts := by
  rw [Lane.count,given.parts hc] at pos
  split at pos
  · assumption
  · omega

theorem base (p : Bool) : L.base p = (L.C.prior j).clearBase p.toNat := by
  have turn : L.w.first.get 1 = ((L.C.prior j).turn+2)%3 :=
    (given.first 1 (by decide)).trans (Nat.mod_eq_of_lt (by
      change ((L.C.prior j).turn+2)%3 < 2^32
      omega))
  have size : L.w.first.get 2 = L.C.size := by
    have h : L.w.first.get 2 = (L.C.prior j).size%2^32 := given.first 2 (by decide)
    rw [h,Calls.prior_size,Nat.mod_eq_of_lt hc.room.2.2]
  have np := hc.prior_parts_le j
  have parts : L.w.first.get 3 = (L.C.prior j).parts :=
    (given.first 3 (by decide)).trans (Nat.mod_eq_of_lt (by
      change (L.C.prior j).parts < 2^32
      omega))
  have hp : p.toNat < 2 := by cases p <;> decide
  have small := Nat.mul_le_mul_left (L.C.prior j).parts
    (show ((L.C.prior j).turn+2)%3 ≤ 2 by omega)
  rw [Lane.base,Lane.width,Lane.part,given.parts hc,parts,size,turn,
    Nat.mod_eq_of_lt hc.room.2.2,Nat.mod_eq_of_lt (show ((L.C.prior j).turn+2)%3 < 256 by omega),
    Nat.mod_eq_of_lt (by omega),Calls.clearBase,Calls.prior_size,Nat.mul_comm]
  rw [Nat.mul_comm (L.C.prior j).parts]

end Lane.Given
end Lachesis.AllReduce.Clear
