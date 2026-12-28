import Kernels.FA4SplitContext.FStages
import Kernels.FA4SplitContext.FBarRegs

/-! # Ring indices are bounded on every visible path -/
namespace Lachesis.FA4SplitContext.Tile.Stage
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State}

theorem seed {tid x : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid x (tid/32))) :
    Index s := by
  refine ⟨0,by decide,?_⟩
  intro d hd active
  rw [pc] at active
  rcases List.mem_cons.mp hd with rfl|rest
  · exact h (x:=37) (v:=1024) rfl
  have no : stages.tail.all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d rest
  rw [active] at bad
  contradiction

theorem along {i n : Nat} (ht : t.1.val = 1) (init : Index s)
    (reg : body s.pc) (run : Corr.Route H t i s n z) : Index z := by
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (advance H ht reg init h) (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile.Stage

#print axioms Lachesis.FA4SplitContext.Tile.Stage.along
