import Kernels.FA4SplitContext.CopySegment

/-! # Pairs of key and value transfers on the elected loader lane

The prologue adds two query transfers and acquires the edited map.
Every subsequent pair has the same eighteen entries. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Index
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {k fk : KLaunch} {e : Env Reg Location}
  {x h b pair lo hi j i u d pc top n a r : Nat} {y : Entry Location}

def key (j : Nat) := if j=0 then 0 else 21+18*j
def value (j : Nat) := 31+18*j
def query (u : Nat) := 10+10*u

theorem key_val : key j + 10 ≤ value j := by unfold key value;split <;> omega
theorem val_key : value j + 8 = key (j+1) := by unfold key value;split <;> omega

theorem loop_at (hj : j<n)
    (get : (issuePair c k fk e e.lane x b h (a+2*j) (c.k b+64*(top-(r+j))))[i]?=some y) :
    (moreKeys c k fk e e.lane x b h top n a r)[18*j+i]?=some y := by
  induction n generalizing a r j with
  | zero => omega
  | succ n ih =>
    rw [moreKeys]
    have len : (issuePair c k fk e e.lane x b h a (c.k b+64*(top-r))).length=18 := by
      simp only [issuePair,keys,values,byWinner,beginKV,if_pos rfl]
      rfl
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at get
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
      exact get
    | succ j =>
      rw [List.getElem?_append_right (by omega),len,
        show 18*(j+1)+i-18=18*j+i by omega]
      apply ih (by omega)
      rwa [show a+2+2*j=a+2*(j+1) by omega,show r+1+j=r+(j+1) by omega]

theorem later (ne : b≠4294967295) (hj : j<hi-1-lo)
    (get : (issuePair c k fk e e.lane x b h (2*(j+1))
      (c.k b+64*(hi-1-(j+1))))[i]?=some y) :
    (copies e e.lane c k fk x b pair h 4294967295 lo hi)[key (j+1)+i]?=some y := by
  rw [copies]
  suffices tail : ∀ (ls : List (Entry Location)), ls.length=39 →
      (ls ++ moreKeys c k fk e e.lane x b h (hi-2) (hi-1-lo) 2 0)[key (j+1)+i]?=some y by
    apply tail
    simp only [keys,queries,values,byWinner,beginKV,beginQ,if_pos rfl,acquireAt,if_neg ne]
    rfl
  intro ls len
  rw [← val_key,value,List.getElem?_append_right (by omega),len,
    show 31+18*j+8+i-39=18*j+i by omega]
  apply loop_at hj
  rwa [show 2+2*j=2*(j+1) by omega,show hi-2-(0+j)=hi-1-(j+1) by omega]

end Lachesis.FA4SplitContext.Tile.Loader.Index
