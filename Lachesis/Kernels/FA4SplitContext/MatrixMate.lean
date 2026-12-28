import Kernels.FA4SplitContext.MatrixMateOffers
import Kernels.FA4SplitContext.MatrixMateRefusal

/-! # The first load wait after an agreed issue completes

An intervening wait would change which meeting the peers need to
match. Choose the first one before applying `SameWait`. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {r : Record}
  {i j m pc addr : Nat} {ins : Offers}

theorem mate (all : ∀ t, H.Present t) (sync : SameWait H) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r) (load : Load r) (ag : Prepare.Agrees pc addr r)
    (mark : ownAt H.runs t i 1 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins))
    (lt : i < j) (h : End H t j) :
    ∃ k, i < k ∧ k ≤ j ∧ ∃ w, H.X.ev w = .own t (t,k) 2 (.asyncWait (.tc false)) := by
  classical
  have found : ∃ k, i < k ∧ End H t k := ⟨j,lt,h⟩
  obtain ⟨later,s,u,line,good|bad⟩ := Nat.find_spec found
  · refine ⟨Nat.find found,later,Nat.find_min' found ⟨lt,h⟩,all t (j:=0) ?_⟩
    rw [ownAt,good]
    rfl
  have first : ∀ j', i < j' → j' < Nat.find found → ¬End H t j' :=
    fun _ hi small hit => Nat.find_min found small ⟨hi,hit⟩
  have meet : ownAt H.runs t (Nat.find found) 0 0 =
      some (.meet ((S.prog.env t).meet full s.meets) ⟨s.pc,0⟩ u.ins) := by
    rw [ownAt,bad]; rfl
  exact (not_refused H ht line (peers_at_wait sync ht hr load ag mark later first line meet) bad).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.mate
