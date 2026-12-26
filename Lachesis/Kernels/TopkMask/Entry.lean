import Kernels.TopkMask.RangeSteps
import Kernels.TopkMask.RangeEntry
import Kernels.TopkMask.Script

/-! # The start and the parameter record of each call

A wrong reply stops the accounting at its own instruction. This is
essential when following only the done records of a stall. -/

namespace Lachesis.TopkMask
open Front Flow
namespace Entry
variable {S : Launches} {t : S.Thread} {m n : Nat}

def refused (t : S.Thread) (rec : StepOut (Option Nat × Loc)) : Prop :=
  ∃ j p v, text.program.params[j]? = some p ∧ rec = paramRecord t p v ∧
    v ≠ .num (S.launches[t.1].ℓ.arg j)

noncomputable def param (t : S.Thread) (pc j : Nat) (tail : Script (Option Nat × Loc) Nat) :=
  match text.program.params[j]? with
  | some p => Script.put pc (paramRecord t p (.num (S.launches[t.1].ℓ.arg j))) tail
  | none => tail

theorem edge (t : S.Thread) (pc j : Nat) (tail : Script (Option Nat × Loc) Nat) :
    ParamEdge (Script.plan (S.prog.env t) (refused t)) t m (param t pc j tail) tail j := by
  intro p hp
  simp only [param, hp]
  exact ⟨⟨some pc, Script.puts⟩, fun v hv => ⟨some pc, j, p, v, hp, rfl, hv⟩⟩

noncomputable def params (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) : Nat → Script (Option Nat × Loc) Nat
  | 0 => tail
  | k+1 => let i := 7-k
           param t i (if i < 3 then i else i+1) (params t tail k)

noncomputable def start (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) :=
  let q := params t tail 8
  if t.1.val = 0 then q else Script.put Site.length ⟨[[.asyncWait .start]], []⟩ q

theorem go (H : History S) {tail : Script (Option Nat × Loc) Nat}
    (body : Go (S.prog.env t) (fun _ _ => True)
      (Script.plan (S.prog.env t) (refused t)) (fun _ => True) n 8 0
      (paramRegs S.launches[t.1].ℓ ++ entryRegs t) tail) :
    Sim (S.prog.env t) (fun _ _ => True)
      (Script.plan (S.prog.env t) (refused t)) (n+10) (S.prog.env t).start (start t tail) := by
  refine H.initial_sim (q' := params t tail 8) (fun h => ite_eq_left h)
    (fun h => ?_) (H.params (fun i => params t tail (8-i)) ?_ body)
  · simp only [start, ite_eq_right (Nat.ne_of_gt h)]
    exact ⟨some Site.length, Script.puts⟩
  · intro i hi
    have eq : 8 - i = 8 - (i+1) + 1 := by omega
    rw [eq, params, show 7 - (8 - (i+1)) = i by omega]
    exact edge t i (if i < 3 then i else i+1) (params t tail (8-(i+1)))

end Entry
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Entry.go
