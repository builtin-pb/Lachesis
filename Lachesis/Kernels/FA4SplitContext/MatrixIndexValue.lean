import Kernels.FA4SplitContext.MatrixIndex

/-! # Value products and the two waits and fences that authorize them -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x u n j k d i : Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def pcV (n u j : Nat) := if j=n then 2086+30*u else 1818+123*u

theorem v_at (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) (hd : d<4) :
    ∃ pc, (visit e e.lane x 0 0 n)[v n u j d]? =
      some (sum pc x u ((2*j+1)%4) d (decide (j+d≠0))) := by
  refine ⟨pcV n u j + (if d<2 then 9+3*d else 11+3*d),?_⟩
  apply in_pair hj
  by_cases z : j=n <;>
    simp only [pair,pcV,start,z,if_false,if_true,if_pos rfl,lastPair,lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,
      List.cons_append,List.nil_append] <;>
    interval_cases u <;> interval_cases d <;>
    first | rfl | (rw [decide_eq_true (by omega : _+_≠(0:Nat))]; rfl)

theorem wait_at (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) (h : Bool) :
    ∃ pc, (visit e e.lane x 0 0 n)[wait n u j h]? =
      some (observe pc (shared x ((if h then 128 else 112)+8*u) 8) (Phase.odd .parity (j%2))) := by
  refine ⟨if h then pcV n u j+13 else if j=n then 2075+36*u else 1807+129*u,?_⟩
  apply in_pair hj
  by_cases z : j=n <;>
    simp only [pair,pcV,start,z,if_false,if_true,if_pos rfl,lastPair,lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,
      List.cons_append,List.nil_append] <;>
    cases h <;> interval_cases u <;> rfl

theorem after_at (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) (h : Bool) :
    ∃ pc, (visit e e.lane x 0 0 n)[after n u j h]? = some (fenceAt pc .tcAfter) := by
  refine ⟨pcV n u j + if h then 14 else 7,?_⟩
  apply in_pair hj
  by_cases z : j=n <;>
    simp only [pair,pcV,start,z,if_false,if_true,if_pos rfl,lastPair,lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,
      List.cons_append,List.nil_append] <;>
    cases h <;> interval_cases u <;> rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.v_at
