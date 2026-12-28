import Kernels.FA4SplitContext.CopyPolicy
import Kernels.FA4SplitContext.CorrTrim

/-! # Decoding each elect and skipping only on losing lanes -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {L : Type} {e : Env Reg L} {winner : Fin 32}
  {r : Regs} {pc m n x k : Nat} {tail : List (Entry L)} {a : Entry L}

def ballot (e : Env Reg L) (winner : Fin 32) (x : Nat) (r : Regs) : Regs :=
  [(x+2,ind (winner ≠ e.lane)),(x+1,ind (winner = e.lane)),(x,winner.val)] ++ r

theorem choice (text : OfText e forward.line 5309 0) (pick : e.elected full = some winner)
    (low : Below x r)
    (hp : Nat.blt (pc+2) 5309 = true)
    (el : forward.line pc = (none,.elect x (x+1) (.imm full)))
    (neg : forward.line (pc+1) = (none,.alu (.not 1) (x+2) [.reg (x+1)]))
    (br : forward.line (pc+2) = (some (x+2,true),.bra (pc+3+k)))
    (next : Walk e n (pc+3+k) (m+1) r tail)
    (issue : Walk e n (pc+3+k) (m+1) r tail → Walk e (n+k) (pc+3) (m+1) (ballot e winner x r) (a :: tail)) :
    Walk e (n+k+3) pc m r (byWinner e winner pc a ++ tail) := by
  have lt := Nat.blt_eq.mp hp
  simp only [byWinner,List.cons_append]
  refine elect text (Nat.blt_eq.mpr (by omega)) el pick ?_
  refine Go.alu (ns:=[ind (winner = e.lane)]) text (Nat.blt_eq.mpr (by omega)) neg (by simp [vals,opd,List.lookup_cons]) rfl rfl ind_not ?_
  by_cases wins : winner = e.lane
  · simp only [if_pos wins,List.cons_append,List.nil_append]
    exact Go.past (w:=ind (winner ≠ e.lane)) text hp br (by simp [List.lookup_cons]) (ind_zero (not_not.mpr wins)) (issue next)
  · simp only [if_neg wins,List.nil_append]
    refine Go.taken (w:=ind (winner ≠ e.lane)) text hp br (by simp [List.lookup_cons]) (ind_ne.mpr wins) ?_
    exact Go.mono (trim 3 low (by simp [Nat.ble_eq]) rfl next) (by omega)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.choice
