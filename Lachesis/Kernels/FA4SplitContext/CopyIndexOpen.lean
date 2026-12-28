import Kernels.FA4SplitContext.CopyIndexLoad

/-! # A pair of parity tests before each K or V announcement -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Index
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {k fk : KLaunch} {e : Env Reg Location}
  {x h b pair lo hi j i u d pc top n a r : Nat} {y : Entry Location}

def openAt (j : Nat) := if j%2=0 then key (j/2) else value (j/2)
def parts (j : Nat) := if j%2=0 then 3 else 2

theorem even (j) : openAt (2*j)=key j := by rw [openAt,if_pos (by omega : 2*j%2=0)];congr;omega
theorem odd (j) : openAt (2*j+1)=value j := by rw [openAt,if_neg (by omega : ¬(2*j+1)%2=0)];congr;omega
theorem space (lt : i<j) : openAt i+4+2*parts i ≤ openAt j := by
  unfold openAt key value parts
  split_ifs <;> omega
theorem strict : StrictMono openAt := fun i j h => by have := space h;omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem test_at (e : Env Reg Location) (c : FA4SplitContext.Call) (k fk : KLaunch)
    (x pair h : Nat) (ne : b≠4294967295) (hj : j/2≤hi-1-lo) (sel : Bool) :
    ∃ pc, (copies e e.lane c k fk x b pair h 4294967295 lo hi)[openAt j+sel.toNat]? = some (observe pc (shared x (if sel then fullOff j else emptyOff j) 8)
        (Phase.odd .parity (producer j))) := by
  obtain ⟨r,rfl|rfl⟩ : ∃ r, j=2*r ∨ j=2*r+1 := ⟨j/2,by omega⟩
  · rw [even]
    cases r with
    | zero =>
      refine ⟨1043+2*sel.toNat,?_⟩
      cases sel <;> rfl
    | succ r =>
      refine ⟨1219+2*sel.toNat,?_⟩
      apply later ne (by omega : r<hi-1-lo)
      cases sel <;> rfl
  rw [odd]
  cases r with
  | zero =>
    refine ⟨1182+2*sel.toNat,?_⟩
    simp only [copies,value,beginKV,beginQ,keys,queries,byWinner,if_pos rfl,
      acquireAt,if_neg ne,List.cons_append,List.nil_append]
    cases sel <;> rfl
  | succ r =>
    refine ⟨1272+2*sel.toNat,?_⟩
    rw [show value (r+1)+sel.toNat=key (r+1)+(10+sel.toNat) by rw [← val_key,value,value];omega]
    apply later ne (by omega : r<hi-1-lo)
    simp only [issuePair,beginKV,keys,byWinner,if_pos rfl,List.cons_append,List.nil_append]
    cases sel <;> rfl

end Lachesis.FA4SplitContext.Tile.Loader.Index
