import Kernels.FA4SplitContext.SoftActive
import Kernels.FA4SplitContext.SoftLaunch

/-! # There is one nonempty instruction record per softmax script entry -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {B : Block c} {D : Transcript} {j k pc i : Nat} {x : Entry Location}

theorem part_active : (place t D j pc i).Active := by
  rintro _ _ ⟨_,_,h⟩
  exact Entry.Active.tensor h

theorem scalar_active {A v} : (scalar pc (laneWord t i) A v).Active := by
  rintro _ _ ⟨_,_,_,rfl⟩
  simp

private theorem initial_active : ∀ y ∈ initialScan c p f t, y.Active := by
  simp only [initialScan,scan,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Entry.Active.load,Entry.Active.adjust,Entry.Active.named,
    rounds_active,loads_active,and_true,true_and]
  exact ⟨fun _ h => startup_active h,loads_active,rounds_active⟩

theorem prior_active : ∀ y ∈ priorBlock p f t B, y.Active := by
  unfold priorBlock choices prior
  split_ifs <;>
    simp only [prefixes,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,initial_active,Entry.Active.load,Entry.Active.meeting,and_true,true_and] <;>
    exact initial_active

theorem stores_active : ∀ y ∈ stores f t D j pc, y.Active := by
  unfold stores give
  dsimp only
  split_ifs <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Entry.Active.tcWait,part_active,Entry.Active.fence,Entry.Active.arrive,Entry.Active.warp,
    Entry.Active.meeting,true_and,and_true]

private theorem more_active {r : Nat} : ∀ y ∈ more f t D i k j r, y.Active := by
  induction r generalizing j with
  | zero => simp [more]
  | succ r ih =>
    refine List.forall_mem_append.mpr ⟨?_,ih⟩
    simp only [moreBlock,again,readFlag,retrieve,correction,arrive64,List.forall_mem_cons,
      List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,Entry.Active.wait,
      Entry.Active.readTensor,scalar_active,Entry.Active.fence,Entry.Active.named,
      stores_active,true_and,and_true]
    exact stores_active

theorem blocks_active : ∀ y ∈ blocks f t B D i k, y.Active := by
  simp only [blocks,openBlock,ready,readFlag,retrieve,arrive64,report,List.forall_mem_cons,
    List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,Entry.Active.wait,
    Entry.Active.readTensor,scalar_active,Entry.Active.fence,Entry.Active.named,
    stores_active,more_active,true_and,and_true]
  exact ⟨stores_active,more_active⟩

theorem trace_active : ∀ y ∈ trace p f t B D, y.Active := by
  simp only [trace,pickup,closing,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,prior_active,blocks_active,Entry.Active.wait,Entry.Active.twin,
    Entry.Active.arrive,Entry.Active.named,Entry.Active.endStep,true_and,and_true]
  exact ⟨prior_active,blocks_active⟩

theorem standby_active : ∀ y ∈ standby c p f t, y.Active := by
  simp only [standby,closing,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,initial_active,Entry.Active.wait,Entry.Active.named,
    Entry.Active.endStep,true_and,and_true]
  exact initial_active

end Lachesis.FA4SplitContext.Soft
