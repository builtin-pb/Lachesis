import Kernels.FA4SplitContext.SoftRecord
import Kernels.FA4SplitContext.InitLaunch
import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.CorrTensorCells
import Kernels.FA4SplitContext.CorrTensorWait
import Kernels.FA4SplitContext.TileSync
import Kernels.FA4SplitContext.TileInitial

/-! # Forward script indices include each meeting, read and wait -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile
open Dispatch (Location)

namespace Prepare.Entry.Active
variable {L : Type} {e : Env Reg L} {pc n v j a : Nat} {x y : List L}

theorem load : (read pc x v).Active := by rintro _ _ ⟨_,rfl⟩; simp
theorem twin : (twins pc x y v j).Active := by rintro _ _ ⟨_,_,rfl⟩; simp
theorem wait {odd} : (observe pc x odd).Active := by rintro _ _ ⟨_,_,rfl⟩; simp
theorem arrive : (release pc x n).Active := by rintro _ _ ⟨_,rfl⟩; simp
theorem endStep : (Tile.leave (L:=L)).Active := by rintro _ _ rfl; simp
theorem fence {op} : (fenceAt (L:=L) pc op).Active := by rintro _ _ rfl; simp
theorem start : (Tile.start (L:=L)).Active := by rintro _ _ rfl; simp
theorem initFence : (Tile.initFence (L:=L) pc).Active := by rintro _ _ rfl; simp
theorem fresh {count} : (Tile.fresh pc x count).Active := by rintro _ _ rfl; simp

theorem meeting {g} : (exchange e pc g).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

theorem adjust {l} : (Tile.adjust e pc l).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

theorem named {id halt} : (Prepare.named e pc id n halt).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

theorem barrier : (Prepare.barrier e pc).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

theorem warp : (warpSync e pc).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

theorem tensor {kind ops check} : (Prepare.tensor e pc a kind ops check).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp

theorem readTensor {w} : (Prepare.tcRead e pc a x w).Active := tensor

theorem tcWait {store} : (tensorWait e pc store).Active := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> simp [StepOut.fail,syncEvs]

end Prepare.Entry.Active

namespace Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {x : Entry Location} {L : Type} {e : Env Reg L}

private theorem init_active {bytes : Nat → Nat → List L} {winner : Fin 32} :
    ∀ y ∈ initWork e bytes winner, y.Active := by
  by_cases won : winner = e.lane <;>
    simp only [initWork,stageInputs,stageOutputs,stageCorrections,stageMail,won,↓reduceIte,
      List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,
      Entry.Active.meeting,Entry.Active.fresh,Entry.Active.initFence,Entry.Active.barrier,
      true_and,and_true]

theorem startup_active (hx : x ∈ startup c f t (t.2.2.val/32)) : x.Active := by
  rw [startup,List.mem_append] at hx
  rcases hx with early|rest
  · have all : ∀ y ∈ firstSteps c t (t.2.2.val/32), y.Active := by
      simp only [firstSteps,arguments,broadcasts,List.forall_mem_cons,List.forall_mem_append,
        List.not_mem_nil,false_implies,implies_true,Entry.Active.start,Entry.Active.meeting,
        Entry.Active.load,Entry.Active.twin,true_and,and_true]
    exact all x early
  split at rest
  · exact init_active x rest
  have all : ∀ y ∈ joinInit (S.prog.env t), y.Active := by
    simp only [joinInit,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Entry.Active.initFence,Entry.Active.barrier,true_and,and_true]
  exact all x rest

theorem loads_active {M : Buffer → Nat → List L} {r : Scan} {b : Nat} :
    ∀ y ∈ loads e M r c b, y.Active := by
  unfold loads fetch requestCount
  dsimp only
  split_ifs <;> simp only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,Entry.Active.meeting,Entry.Active.load,true_and,and_true]

theorem rounds_active {pc k : Nat} {v : Nat → Nat} :
    ∀ y ∈ rounds e pc k v, y.Active := by
  simp only [rounds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Entry.Active.meeting,true_and,and_true]

end Tile
end Lachesis.FA4SplitContext
