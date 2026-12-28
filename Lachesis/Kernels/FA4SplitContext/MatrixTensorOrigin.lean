import Kernels.FA4SplitContext.MatrixTensorRoutes
import Kernels.FA4SplitContext.MatrixTensorBulk
import Kernels.FA4SplitContext.MatrixTensorMma
import Kernels.FA4SplitContext.MatrixTensorIssue
import Kernels.FA4SplitContext.MatrixTensorAlloc

/-! # Soundness of the classification for an arbitrary issued record -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

theorem routing (lt : pc < 5309) :
    routes pc (lineAt pc).2 ∧ ∀ q ∈ Combine.Control.targets pc 5311 (lineAt pc).2, transition pc (lineAt pc) q := by
  have ok := List.all_eq_true.mp checked pc (List.mem_range.mpr lt)
  simpa only [schedule,Bool.and_eq_true,List.all_eq_true] using ok

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem route (good : routes s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) :
    Origin t.2.1.val s.pc r := by
  unfold routes at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .none (independent_step H ht plain step)
  split at good
  · exact reserve H ht step
  · exact store step
  · exact mma H ht step
  · exact free H ht (Nat.beq_eq.mp good) step
  · exact load (by simpa only [Hot,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] using good) step
  · exact .none (bulk_far H ht step)
  contradiction

theorem valid (lt : s.pc < 5309) (hv : Valid (S.prog.env t) s r z) :
    Origin t.2.1.val s.pc r := by
  obtain ⟨_,code,_⟩ := decoded_step H ht (.inl hv)
  have good := (routing lt).1
  generalize hline : lineAt s.pc = line at code good
  obtain ⟨g,op⟩ := line
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · exact route H ht good h
  exact .none (by constructor <;> simp)

theorem origin (lt : s.pc < 5309) (next : Next (S.prog.env t) s r z) :
    Origin t.2.1.val s.pc r := by
  rcases next with h|h
  · exact valid H ht lt h
  cases h with
  | error => exact Origin.fail (.none (by constructor <;> simp))
  | @unset _ _ _ _ full _ _ _ fill hv _ =>
    exact Origin.fail (valid H ht (s:={s with regs:=full}) lt hv)

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.origin
