import Kernels.FA4SplitContext.InputUnitLocal

/-! # Global unit traffic belongs to warp 14
The two local tensor transfers and the unpaired matrix instruction
see identical operands with global addressing disabled. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow
open Corr.Fix.Overlay.Query (loader)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {u : Told} {v : Pick}
  {i : Instr Reg} {e : Env Reg Location}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem mma_eq {k d o x y b id m scales en} (hp : e.pair=none) :
    Instr.step (localOnly e) s u v (.mma k d o x y b id m scales en) =
      Instr.step e s u v (.mma k d o x y b id m scales en) := by
  have sides : (localOnly e).sides = some [.own] := by
    unfold Env.sides
    rw [show (localOnly e).pair=none from hp]
  have original : e.sides=some [.own] := by unfold Env.sides;rw [hp]
  simp only [Instr.step,sides,original,Option.bind_eq_bind,Option.bind_some]
  rfl

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 900000 in
private theorem local_or_load (good : Matrix.Tensor.routes s.pc i)
    (toward : Corr.Fix.Overlay.Query.examine s.pc i)
    (step : Instr.step (S.prog.env t) s u v i = some (r,z)) :
    loader s.pc ∨ Safe S r := by
  unfold Corr.Fix.Overlay.Query.examine at toward
  rcases Bool.or_eq_true_iff.mp toward with yes|rest
  · exact .inl yes
  right
  unfold Matrix.Tensor.routes at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact independent_step H ht plain step
  split at good
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := step
    simp [Safe,tcStep_unit q]
  · exact safe H ht step rfl
  · exact safe H ht step (mma_eq (plain H ht).1)
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,q⟩ := step
    simp [Safe,tcStep_unit q]
  · exact safe H ht step rfl
  · cases rest
  contradiction

theorem route : Criterion H t (fun pc r => loader pc ∨ Safe S r) := by
  refine ⟨fun _ => .inr (by simp [Safe]),fun h => h,?_⟩
  intro s z r u v op small _ _ hline step
  have toward := List.all_eq_true.mp Corr.Fix.Overlay.Query.tested _
    (List.mem_range.mpr small)
  have good := (Matrix.Tensor.routing small).1
  rw [←hline] at good toward
  exact local_or_load H ht good toward step

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.route
