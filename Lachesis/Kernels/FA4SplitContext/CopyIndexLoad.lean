import Kernels.FA4SplitContext.CopyIndex

/-! # Script entry of every 64-column transfer -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Index
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {k fk : KLaunch} {e : Env Reg Location}
  {x h b pair lo hi j i u d pc top n a r : Nat} {y : Entry Location}

open Strip
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable (e : Env Reg Location) (c : FA4SplitContext.Call) (k fk : KLaunch) (x pair h : Nat)
  (ne : b≠4294967295)

theorem q_at (lo hi b : Nat) (hu : u<2) (hd : d<3) :
    ∃ pc, (copies e e.lane c k fk x b pair h 4294967295 lo hi)[query u+(5+2*d)]? =
      some (direct pc c k x .q c.queries (64*d) (c.q b+pair*256+128*u) h
        (Loader.query u d) (8*u)) := by
  refine ⟨1104+46*u+11*d,?_⟩
  simp only [copies,query,beginKV,beginQ,keys,queries,byWinner,if_pos rfl,
    List.cons_append,List.nil_append]
  interval_cases u <;> interval_cases d <;> rfl

theorem k_at (hj : j≤hi-1-lo) (hd : d<3) (ne : b≠4294967295) :
    ∃ pc, (copies e e.lane c k fk x b pair h 4294967295 lo hi)[key j+(5+2*d)]? =
      some (direct pc c k x .k c.keys (64*d) (c.k b+64*(hi-1-j)) h
        (slice (2*j) d) (fullOff (2*j))) := by
  cases j with
  | zero =>
    refine ⟨1064+11*d,?_⟩
    simp only [copies,key,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases d <;> rfl
  | succ j =>
    refine ⟨1241+11*d,?_⟩
    apply later ne hj
    simp only [issuePair,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases d <;> rfl

include ne in
theorem v_at (hj : j≤hi-1-lo) (hd : d<2) :
    ∃ pc, 1191≤pc ∧ pc<1303 ∧
      (copies e e.lane c k fk x b pair h 4294967295 lo hi)[value j+(5+2*d)]? =
      some (indirect pc c k fk x (c.k (b+1)) (64*d) (c.k b+64*(hi-1-j)) h
        (slice (2*j+1) d) (fullOff (2*j+1))) := by
  cases j with
  | zero =>
    refine ⟨1197+7*d,by omega,by omega,?_⟩
    simp only [copies,value,beginKV,beginQ,keys,queries,values,byWinner,if_pos rfl,
      acquireAt,if_neg ne,List.cons_append,List.nil_append]
    interval_cases d <;> rfl
  | succ j =>
    refine ⟨1287+7*d,by omega,by omega,?_⟩
    rw [show value (j+1)+(5+2*d)=key (j+1)+(15+2*d) by rw [← val_key,value,value];omega]
    apply later ne hj
    simp only [issuePair,beginKV,keys,values,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    interval_cases d <;> rfl

end Lachesis.FA4SplitContext.Tile.Loader.Index
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Index.v_at
