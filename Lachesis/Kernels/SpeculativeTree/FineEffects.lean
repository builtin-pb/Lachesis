import Kernels.SpeculativeTree.FineSlotCases
import Kernels.SpeculativeTree.FinePhaseAligned

/-! # The only external write is the token. No record reports failure. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Chunk
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Fine.Trace} {i : Nat} {r : Record}

theorem Trace.clean (fit : d.Fits x t) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (d.plan x t).events) : r.fails = false := by
  by_contra bad
  rcases Check.cases fit hu hr (fun h _ => (bad h).elim) with
    (⟨_,_,rfl⟩|⟨_,_,_,_,_,_,_,_,_,rfl⟩)|⟨_,_,rfl⟩ <;> exact bad rfl

theorem Trace.external (fit : d.Fits x t) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (d.plan x t).events) (bad : ¬Raw.Local t r) :
    t.2.2.val = 0 ∧ i = d.outputAt x t ∧ r = tokenWrite x t := by
  apply (Check.cases fit hu hr (fun _ h => (bad h).elim)).resolve_left
  rintro (⟨_,_,rfl⟩|⟨_,_,_,_,_,_,_,_,_,rfl⟩) <;> apply bad
  · simp [Raw.Local,writeVec,Raw.internal,AllReduce.sharedVec,AllReduce.sharedBytes,Vars.spaceOf,
      List.range_succ]
    constructor <;> rintro _ a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact ⟨rfl,by intro h; cases h⟩
  · simp [Raw.Local,takeMin,Raw.internal,FinalShared.bytes,AllReduce.sharedBytes,Vars.spaceOf]

theorem Trace.output (d : Fine.Trace) (x : Batch) (hz : t.2.2.val = 0) :
    (d.outputAt x t,tokenWrite x t) ∈ (d.plan x t).events := by
  apply Plan.mem_add.mpr
  refine .inr ⟨readSteps x t.2.1.val+9,?_,rfl⟩
  simp [exitEvents,storeEvents,hz]

theorem Trace.exit (d : Fine.Trace) (x : Batch) (t : S.Thread) :
    ∃ i, (i,(⟨[[.exit]],[]⟩ : Record)) ∈ (d.plan x t).events := by
  let i := (0 + readSteps x t.2.1.val) + (storeSteps t - 1)
  refine ⟨(d.beforeExit x t).count+i,Plan.mem_add.mpr (.inr ⟨i,?_,rfl⟩)⟩
  exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

theorem Trace.output_lt (d : Fine.Trace) (x : Batch) (hz : t.2.2.val = 0) :
    d.outputAt x t + 1 < (d.plan x t).count := by
  simp only [Trace.outputAt,Trace.plan,Plan.add,exitSteps,storeSteps,ite_eq_left hz]
  omega

private theorem reduced_bound (x : Batch) (t : S.Thread) (a : Detail) (p : Plan) (c y : Nat) :
    (a.beforeMin p x t c y).count ≤ p.count + 300 := by
  have hc : cost x t.2.1.val c t.2.2.val ≤ 17 := by unfold cost;split_ifs <;> decide
  have hl : leaderCost t.2.2.val ≤ 1 := by unfold leaderCost;split <;> decide
  have ht : totalSteps t ≤ 45 := by unfold totalSteps;split <;> decide
  have hw : warpSteps t ≤ 54 := by unfold warpSteps;split <;> decide
  have he : edgeSteps t ≤ 7 := by unfold edgeSteps;split <;> decide
  simp only [Detail.beforeMin,reduced,scanned,compared,Plan.add,frontSteps,reduceSteps]
  omega

theorem Trace.bound (fit : d.Fits x t) : (d.plan x t).count ≤ 2^23 := by
  have ee : History.entryStep t ≤ 2 := by unfold History.entryStep;split <;> decide
  have ep : exitSteps x t ≤ 19 := by unfold exitSteps readSteps storeSteps;split_ifs <;> decide
  have ec := fit.coarse.end_lt
  have ht : totalSteps t ≤ 45 := by unfold totalSteps;split <;> decide
  have hcan : candidateSteps t ≤ 16 := by unfold candidateSteps leaderCost;split <;> decide
  have ec' : (coarsePlan d.coarse x t).count = d.coarse.second+1 := rfl
  simp only [Trace.plan,Plan.add,Trace.beforeExit]
  split
  · dsimp only; omega
  next c _ =>
    have := reduced_bound x t d.detail (coarsePlan d.coarse x t) c d.y
    have := min_steps_bound x t c
    simp only [fallbackPlan,proposed]
    split <;> simp only [Plan.add] <;> omega

end Lachesis.SpeculativeTree.Fine
