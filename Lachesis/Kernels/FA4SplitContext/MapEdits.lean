import Kernels.FA4SplitContext.Partition

/-! # The ten edits of the V descriptor at F1155–1168

All fields other than dimension 1 preserve the copy of parameter 11,
including the four edits above rank three. Preserve any representation
of the shortened view, not a chosen encoding.
-/
namespace Lachesis.FA4SplitContext
open Front

def edits (c : Call) (b : Nat) : List (MapField × Nat) :=
  [(.address, c.base .v), (.dim 0, 128), (.dim 1, max (c.k (b+1)) 1),
    (.stride 0, 8192), (.dim 2, 16), (.stride 1, 512),
    (.dim 3, 1), (.stride 2, 0), (.dim 4, 1), (.stride 3, 0)]

namespace Host
variable {c : Call} {p f a : Launched} (H : Host c p f a)
include H

theorem edit_view {b old val : Nat} {field : MapField}
    (hb : b < c.batch) (edit : (field,val) ∈ edits c b) :
    (c.view .v old).set field val =
      some (c.view .v (if field = .dim 1 then c.k (b+1) else old)) := by
  have addr : c.base .v < 2^64 := by
    rw [← H.forwardArgs.1]
    exact Nat.mod_lt _ (by decide)
  have lo : 1 ≤ c.k (b+1) := Nat.succ_le_of_lt
    ((Nat.zero_le _).trans_lt (H.lengths.2.2 b hb).2)
  have hi : c.k (b+1) < 2^32 :=
    ((H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2).trans_lt (by decide)
  simp only [edits,max_eq_left lo,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edit
  rcases edit with e|e|e|e|e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := e
  · rw [Tmap.set, Nat.mod_eq_of_lt addr]
    rfl
  · have pack : (c.view .v old).pack = 1 := rfl
    simp only [Tmap.set, ↓reduceIte,pack,one_dvd,Nat.div_one]; rfl
  · rw [Tmap.set, Nat.mod_eq_of_lt hi]
    simp only [show ¬(1 : Nat) = 0 by decide, ↓reduceIte, one_dvd, Nat.div_one]
    rfl
  all_goals simp [Tmap.set] <;> rfl

theorem edit_bits {b old val bits y : Nat} {field : MapField}
    (hb : b < c.batch) (edit : (field,val) ∈ edits c b)
    (fit : bits < 2^1024) (read : f.ℓ.mapOf bits = some (c.view .v old))
    (guard : ∀ m ∈ (f.ℓ.mapOf bits).bind (·.set field val),
      f.ℓ.mapOf y = some m ∨ ¬∃ z < 2^1024, f.ℓ.mapOf z = some m) :
    f.ℓ.mapOf y = some (c.view .v (if field = .dim 1 then c.k (b+1) else old)) := by
  apply (guard _ (by rw [read,Option.bind_some,H.edit_view hb edit]; rfl)).resolve_right
  by_cases eq : field = .dim 1
  · rw [if_pos eq]
    exact not_not.mpr (H.encodable b hb)
  · rw [if_neg eq]
    exact not_not.mpr ⟨bits,fit,read⟩

end Host

#print axioms Host.edit_bits
end Lachesis.FA4SplitContext
