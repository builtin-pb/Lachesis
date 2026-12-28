import Kernels.FA4SplitContext.CopyIndexLoad

/-! # The elected lane charges the full slot before each strip group -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Index
open Front Flow Prepare
open Dispatch (Location)
variable {b lo hi j : Nat}
variable (e : Env Reg Location) (c : FA4SplitContext.Call) (k fk : KLaunch) (x pair h : Nat)
  (ne : b≠4294967295) (hj : j≤hi-1-lo)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

include ne hj in
theorem k_charge :
    ∃ pc, (copies e e.lane c k fk x b pair h 4294967295 lo hi)[key j+3]? =
      some (release pc (shared x (fullOff (2*j)) 8) 24576) := by
  cases j with
  | zero =>
    refine ⟨1050,?_⟩
    simp only [copies,key,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    rfl
  | succ j =>
    refine ⟨1226,?_⟩
    apply later ne hj
    simp only [issuePair,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    rfl

include ne hj in
theorem v_charge :
    ∃ pc, (copies e e.lane c k fk x b pair h 4294967295 lo hi)[value j+3]? =
      some (release pc (shared x (fullOff (2*j+1)) 8) 16384) := by
  cases j with
  | zero =>
    refine ⟨1189,?_⟩
    simp only [copies,value,beginKV,beginQ,keys,queries,values,byWinner,if_pos rfl,
      acquireAt,if_neg ne,List.cons_append,List.nil_append]
    rfl
  | succ j =>
    refine ⟨1279,?_⟩
    rw [show value (j+1)+3=key (j+1)+13 by rw [← val_key,value,value];omega]
    apply later ne hj
    simp only [issuePair,beginKV,keys,values,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    rfl

end Lachesis.FA4SplitContext.Tile.Loader.Index
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Index.v_charge
