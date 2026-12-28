import Kernels.FA4SplitContext.CopyProgressScript

/-! # Meeting immediately preceding each credit or strip
The elected instruction is the first command after the election. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
variable {xs ys : List (Entry Location)} {m j d k l i r n : Nat}

structure Rank (xs : List (Entry Location)) (j m : Nat) : Prop where
  eq : meetings (xs.take j)=m
  last : meetings (xs.take (j-1))< m

namespace Rank

theorem pos (h : Rank xs j m) : 0<j := by
  by_contra! no
  have lo := h.last
  rw [show j-1=j by omega,h.eq] at lo
  omega

theorem fits (h : Rank xs j m) : j≤xs.length := by
  by_contra! no
  have lo := h.last
  rw [List.take_of_length_le (by omega)] at lo
  have eq := h.eq
  rw [List.take_of_length_le (by omega)] at eq
  omega

theorem before (h : Rank xs j m) (lt : i<j) : meetings (xs.take i)< m :=
  (Soft.meetings_mono xs (show i≤j-1 by omega)).trans_lt h.last

theorem append (h : Rank xs j m) : Rank (xs++ys) j m := by
  have le := h.fits
  exact ⟨by rw [List.take_append_of_le_length le,h.eq],by
    rw [List.take_append_of_le_length (by omega)];exact h.last⟩

theorem add (h : Rank ys j m) (len : xs.length=l) (front : meetings xs=r) :
    Rank (xs++ys) (l+j) (r+m) := by
  have := h.pos
  rw [←len,←front]
  constructor
  · rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
      W15.meetings_append,h.eq]
  rw [List.take_append,List.take_of_length_le (by omega),show xs.length+j-1-xs.length=j-1 by omega,
    W15.meetings_append]
  exact Nat.add_lt_add_left h.last _

end Rank
variable {e : Env Reg Location} {x h b pair lo hi top : Nat}
  {c : FA4SplitContext.Call} {kt fk : KLaunch}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
private theorem loop (hj : j<n)
    (here : ∀ a r, Rank (issuePair c kt fk e e.lane x b h a r) d m) :
    Rank (moreKeys c kt fk e e.lane x b h top n k i) (18*j+d) (7*j+m) := by
  induction n generalizing j k i with
  | zero => omega
  | succ n ih =>
    rw [moreKeys]
    cases j with
    | zero => simp only [Nat.mul_zero,Nat.zero_add];exact (here _ _).append
    | succ j =>
      rw [show 18*(j+1)+d=18+(18*j+d) by omega,show 7*(j+1)+m=7+(7*j+m) by omega]
      apply Rank.add (ih (by omega))
      all_goals simp only [issuePair,keys,values,byWinner,beginKV,if_pos rfl,
        W15.meetings_append,List.length_append,List.length_cons,List.length_nil]
      all_goals first | rfl | done

theorem later (ne : b≠4294967295) (hj : j<hi-1-lo)
    (here : ∀ a r, Rank (issuePair c kt fk e e.lane x b h a r) d m) :
    Rank (copies e e.lane c kt fk x b pair h 4294967295 lo hi)
      (Index.key (j+1)+d) (endAt (j+1)+m) := by
  rw [copies,←Index.val_key,Index.value,
    show 31+18*j+8+d=39+(18*j+d) by omega,
    show endAt (j+1)+m=15+(7*j+m) by unfold endAt;omega]
  apply Rank.add (loop hj here)
  all_goals
    simp only [keys,queries,values,byWinner,beginKV,beginQ,if_pos rfl,acquireAt,if_neg ne,
      W15.meetings_append,List.length_append,List.length_cons,List.length_nil]
    first | rfl | done

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.later
