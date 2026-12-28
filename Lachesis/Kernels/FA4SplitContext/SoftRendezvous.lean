import Kernels.FA4SplitContext.SoftCollectives
import Kernels.FA4SplitContext.SoftLaunch

/-! # Uniform classification of the two possible softmax paths -/
namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile
open Dispatch (Location)
namespace Soft
open Corr.Fix (Block)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {x : Entry Location} {e : Env Reg Location}

theorem loads_pulse {M : Buffer → Nat → List Location} {r : Scan} {b : Nat} :
    ∀ y ∈ loads e M r c b, Pulse e y := by
  unfold loads fetch requestCount
  dsimp only
  split_ifs <;> simp only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,Pulse.meeting,Pulse.load,true_and,and_true]

theorem rounds_pulse {pc k : Nat} {v : Nat → Nat} :
    ∀ y ∈ Tile.rounds e pc k v, Pulse e y := by
  simp only [Tile.rounds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Pulse.meeting,true_and,and_true]

variable {B : Block c} {D : Transcript} {j k pc i : Nat}

private theorem initial_pulse : ∀ y ∈ (initialScan c p f t).drop (startup c f t (t.2.2.val/32)).length, Pulse (S.prog.env t) y := by
  simp only [initialScan,List.drop_left,scan,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,Pulse.load,Pulse.adjust,Pulse.opening,
    rounds_pulse,loads_pulse,and_true,true_and]
  exact ⟨loads_pulse,rounds_pulse⟩

theorem prior_pulse : ∀ y ∈ (priorBlock p f t B).drop (startup c f t (t.2.2.val/32)).length, Pulse (S.prog.env t) y := by
  rw [priorBlock,List.append_assoc,List.drop_append_of_le_length (by simp [initialScan])]
  unfold choices prior
  split_ifs <;>
    simp only [prefixes,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,initial_pulse,Pulse.load,Pulse.meeting,and_true,true_and] <;>
    exact initial_pulse

theorem stores_pulse : ∀ y ∈ stores f t D j pc, Pulse (S.prog.env t) y := by
  unfold stores give
  dsimp only
  split_ifs <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Pulse.tcWait,place,Pulse.tcWrite,Pulse.fence,Pulse.arrive,Pulse.warp,
    Pulse.meeting,true_and,and_true]

private theorem more_pulse {r : Nat} : ∀ y ∈ more f t D i k j r, Pulse (S.prog.env t) y := by
  induction r generalizing j with
  | zero => simp [more]
  | succ r ih =>
    refine List.forall_mem_append.mpr ⟨?_,ih⟩
    simp only [moreBlock,again,readFlag,retrieve,correction,arrive64,List.forall_mem_cons,
      List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,Pulse.observe,
      Pulse.tcRead,Pulse.scalarStore,Pulse.fence,Pulse.named,
      stores_pulse,true_and,and_true]
    exact stores_pulse

theorem blocks_pulse : ∀ y ∈ blocks f t B D i k, Pulse (S.prog.env t) y := by
  simp only [blocks,openBlock,ready,readFlag,retrieve,arrive64,report,List.forall_mem_cons,
    List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,Pulse.observe,
    Pulse.tcRead,Pulse.scalarStore,Pulse.fence,Pulse.named,
    stores_pulse,more_pulse,true_and,and_true]
  exact ⟨stores_pulse,more_pulse⟩

theorem trace_pulse : ∀ y ∈ (trace p f t B D).drop (startup c f t (t.2.2.val/32)).length, Pulse (S.prog.env t) y := by
  rw [trace,List.append_assoc,List.drop_append_of_le_length (by simp [priorBlock,initialScan])]
  simp only [pickup,closing,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,prior_pulse,blocks_pulse,Pulse.observe,Pulse.twin,
    Pulse.arrive,Pulse.named,Pulse.endStep,true_and,and_true]
  exact ⟨prior_pulse,blocks_pulse⟩

theorem standby_pulse : ∀ y ∈ (standby c p f t).drop (startup c f t (t.2.2.val/32)).length, Pulse (S.prog.env t) y := by
  rw [standby,List.drop_append_of_le_length (by simp [initialScan])]
  simp only [closing,List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
    false_implies,implies_true,initial_pulse,Pulse.observe,Pulse.named,
    Pulse.endStep,true_and,and_true]
  exact initial_pulse

end Soft
end Lachesis.FA4SplitContext
