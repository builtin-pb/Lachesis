import Kernels.FA4SplitContext.CorrDispatch
import Kernels.FA4SplitContext.CorrStores
import Kernels.FA4SplitContext.CorrOrder
import Kernels.FA4SplitContext.CombinePoint

/-! # Correction segments starting at the stream wait -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/128 = 2)
  {x : Entry Location}

noncomputable def standby (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  startup c f t (t.2.2.val/32) ++ (lead c p t ++ closing (S.prog.env t))

include H ht warp in
theorem standby_path (stop : c.tickets c.batch ≤ t.2.1.val) :
    ∃ z, Nonempty (Combine.Path H t (standby c p f t) z 172) := by
  obtain ⟨z,steps⟩ := H.issued.1 t
  exact ⟨z,segment (enter H ht warp (unused (n:=0) H ht stop)) steps⟩

namespace Block
variable (B : Block c) (A : Nat → Nat → Factors) (F : Nat → Final) (z : Nat → Packed)

noncomputable def trace (p f : Launched) (t : S.Thread) (A : Nat → Nat → Factors)
    (F : Nat → Final) (z : Nat → Packed) :=
  startup c f t (t.2.2.val/32) ++ B.script p f t A F z

def fuel := 1278+467*turns c B.b B.s+179+83

include H ht warp in
theorem path (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val) :
    ∃ st, Nonempty (Combine.Path H t (B.trace p f t A F z) st B.fuel) := by
  obtain ⟨st,steps⟩ := H.issued.1 t
  exact ⟨st,segment (enter H ht warp (B.walk H ht (n:=0) owner A F z)) steps⟩

end Block

include warp in
theorem startup_free (h : x ∈ startup c f t (t.2.2.val/32)) : Passive x := by
  rw [startup,if_neg (by omega)] at h
  rcases List.mem_append.mp h with early|init
  · simp only [firstSteps,List.mem_cons,List.mem_append] at early
    rcases early with rfl|h|h
    · exact .start
    · simp only [arguments,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact .load | exact .twin
    simp only [broadcasts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact .meeting
  simp only [joinInit,List.mem_cons,List.not_mem_nil,or_false] at init
  rcases init with rfl|rfl|rfl|rfl
  · exact .fence
  · exact .barrier
  · exact .fence
  exact .barrier

include warp in
theorem standby_free (h : x ∈ standby c p f t) : Passive x := by
  simp only [standby,List.mem_append] at h
  rcases h with x|x|x
  · exact startup_free warp x
  · exact lead_free x
  exact closing_free x

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.path
