import Kernels.FA4SplitContext.MapStorage

/-! # Distinguishing parameter tensor maps from the per-CTA map in the heap -/

namespace Lachesis.FA4SplitContext.Tile.Strip
open Front
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem params : (S.prog.env t).tmap = fun n => c.maps.lookup n := by
  have maps : (S.prog.env t).tmap = fun i => S.launches[t.1].ℓ.maps.lookup i := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  rw [maps,second H ht,H.contract.maps]

theorem decode : (S.prog.env t).mapOf = f.ℓ.mapOf := by
  have maps : (S.prog.env t).mapOf = S.launches[t.1].ℓ.mapOf := by
    rw [Launches.env_own,Launches.late]
    split <;> rfl
  rw [maps,second H ht]

theorem heap : (S.prog.env t).tmap (c.base .maps + 128*t.2.1.val) = none := by
  rw [params H ht]
  obtain ⟨A,hA,lo,hi⟩ := (H.contract.arrays .maps).2
  have hw := H.first_admits.windows A hA .param paramGeneric slotSpace rfl
  have hx := (map_slot H ht).1
  change c.base .maps + 128 * c.slots ≤ A.base + A.size at hi
  have ne (i : Nat) (h : i ≤ 12) : (c.base .maps + 128*t.2.1.val == paramGeneric + 2^18*i) = false := by
    rw [beq_eq_false_iff_ne]
    unfold slotSpace at hw
    omega
  change ([(paramGeneric + 2^18*10,c.view .q c.queries),
    (paramGeneric + 2^18*11,c.view .k c.keys),
    (paramGeneric + 2^18*12,c.view .v c.keys)] : List (Nat × Tmap)).lookup _ = none
  simp only [List.lookup,ne _ (by decide : 10 ≤ 12),ne _ (by decide : 11 ≤ 12), ne 12 le_rfl]

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.heap
