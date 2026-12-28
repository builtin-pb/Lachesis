import Kernels.SpeculativeTree.FineStart
import Kernels.SpeculativeTree.ChunkLane

/-! # Deterministic work on the nonnegative residuals -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path arrayIndex token tokens weights fourRead)
open FinalShared (dynName scalarName read write)
open CoarseStage (best pref scaled crossing limit)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j k m c : Nat} {x : Batch}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Lachesis.Float

theorem test {y z : Nat} (hy : f32.ex false y = f32.ex false z) (w : Nat) :
    (AluOp.fsetp ⟨false,false,true,false⟩ f32 false 1).apply [w,y] = ind (below z w) := by
  have sw : (f32.ex false w).cmp (f32.ex false z) =
      ((f32.ex false z).cmp (f32.ex false w)).map Ordering.swap := by
    cases f32.ex false w <;> cases f32.ex false z <;>
      simp only [Float.Ex.cmp,Option.map_none,Option.map_some,Option.some.injEq]
    · rename_i s t; cases s <;> cases t <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rw [min_comm]; exact Std.OrientedCmp.eq_swap
  change (if (⟨false,false,true,false⟩ : Float.Rel).holds
    ((f32.ex false w).cmp (f32.ex false y)) then 1 else 0) = _
  rw [hy,sw,below]
  rcases (f32.ex false z).cmp (f32.ex false w) with _|_|_|_ <;> rfl

theorem candidate {x : Batch} {b z : Nat} :
    (AluOp.and 1).apply [ind (below 0 (weights x b z)),ind (z < x.vocab)] =
      ind (below 0 (weights x b z)) := by
  rw [ind_and]
  by_cases hv : z < x.vocab
  · simp only [hv,and_true]
  · rw [weights,residual,ite_eq_right hv]
    rfl

theorem hit_bit {p q : Bool} :
    (AluOp.and 1).apply [ind p,ind q] = ind (q && p) := by
  cases p <;> cases q <;> rfl

end Lachesis.SpeculativeTree.Fine
