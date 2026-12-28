import Kernels.FA4SplitContext.MatrixIndex

/-! # Each score group and its commit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x u n j k d i : Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem q_at (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) (hd : d<12) :
    ∃ pc, (visit e e.lane x 0 0 n)[q u j d]? = some (score pc x u ((2*j)%4) d) := by
  cases j with
  | zero =>
    refine ⟨1686+85*u+d,?_⟩
    simp only [q,if_pos rfl,visit,initialScores,nextScores,give,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> interval_cases d <;> rfl
  | succ j =>
    refine ⟨1920+112*u+d,?_⟩
    rw [q,if_neg (by omega),Nat.add_sub_cancel,show 2*(j+1)=2*j+1+1 by omega,
      Nat.add_assoc (40+62*j+17) (29*u),Nat.add_assoc (40+62*j)]
    apply in_pair (by omega)
    simp only [pair,if_neg (show j≠n by omega),lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> interval_cases d <;> rfl

theorem post_at (e : Env Reg Location) (x : Nat) (hu : u<2) (hj : j≤n) :
    ∃ pc, (visit e e.lane x 0 0 n)[post u j]? = some (signal pc x (96+8*u)) := by
  cases j with
  | zero =>
    refine ⟨1701+85*u,?_⟩
    simp only [post,q,if_pos rfl,visit,initialScores,nextScores,give,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> rfl
  | succ j =>
    refine ⟨1935+112*u,?_⟩
    rw [post,q,if_neg (by omega),Nat.add_sub_cancel,Nat.add_zero,
      Nat.add_assoc (40+62*j+17) (29*u),Nat.add_assoc (40+62*j)]
    apply in_pair (by omega)
    simp only [pair,if_neg (show j≠n by omega),lower,upper,give,sums,scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append]
    interval_cases u <;> rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.q_at
