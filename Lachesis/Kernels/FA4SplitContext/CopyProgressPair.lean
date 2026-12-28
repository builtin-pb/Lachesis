import Kernels.FA4SplitContext.CopyProgressScript

/-! # The ranks of both tests in each key, query and value group -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {winner : Fin 32}
  {x β n m pc j h b r d u tx : Nat} {c : FA4SplitContext.Call} {k fk : KLaunch}

theorem charge (hj : j<2*n) (hp : pc<1304) :
    Piece e x β n (β+turn j) (beginKV e (shared x) winner pc j tx) (β+turn j+1) := by
  apply Piece.wait (.enter hj false)
  apply Piece.wait (.enter hj true)
  apply Piece.local_
  · unfold byWinner
    split <;> simp [show pc+3≠2167 by omega]
  unfold byWinner
  split <;> rfl

theorem qcharge (hu : u<2) (hp : pc<1304) :
    Piece e x β n (β+ask u) (beginQ e (shared x) winner pc u 0) (β+ask u+1) := by
  apply Piece.wait (.query hu false)
  apply Piece.wait (.query hu true)
  apply Piece.local_
  · unfold byWinner
    split <;> simp [show pc+2≠2167 by omega]
  unfold byWinner
  split <;> rfl

theorem key (hp : pc<1304) :
    Piece e x β n m (keys e winner c k x pc j r h) (m+3) := by
  apply Piece.local_
  · by_cases win : winner=e.lane
    all_goals simp (disch:=omega) [keys,byWinner,win]
  by_cases win : winner=e.lane <;> simp only [keys,byWinner,win,if_true,if_false] <;> rfl

theorem value (hp : pc<1304) :
    Piece e x β n m (values e winner c k x pc fk b j r h) (m+2) := by
  apply Piece.local_
  · by_cases win : winner=e.lane
    all_goals simp (disch:=omega) [values,byWinner,win]
  by_cases win : winner=e.lane <;> simp only [values,byWinner,win,if_true,if_false] <;> rfl

theorem query (hp : pc<1304) :
    Piece e x β n m (queries e winner c k x pc u r h) (m+3) := by
  apply Piece.local_
  · by_cases win : winner=e.lane
    all_goals simp (disch:=omega) [queries,byWinner,win]
  by_cases win : winner=e.lane <;> simp only [queries,byWinner,win,if_true,if_false] <;> rfl

theorem pair (pos : 0<j) (bound : j<n) :
    Piece e x β n (β+endAt j) (issuePair c k fk e winner x b h (2*j) r)
      (β+endAt (j+1)) := by
  rw [issuePair]
  have first : β+endAt j=β+turn (2*j) := by unfold turn endAt;split <;> omega
  rw [first]
  have next : β+turn (2*j+1)=β+turn (2*j)+1+3 := by rw [←first,turn,endAt];split <;> omega
  have last : β+endAt (j+1)=β+turn (2*j+1)+1+2 := by unfold turn endAt;split <;> omega
  rw [last]
  refine (((charge (by omega) (by decide)).append (key (by decide))).append ?_).append
    (value (by decide))
  rw [←next]
  exact charge (by omega) (by decide)

end Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece.pair
