import Kernels.SpeculativeTree.FineSlotScan
import Kernels.SpeculativeTree.FineSlotCoarse

/-! # The minimum word is only reset and updated -/

namespace Lachesis.SpeculativeTree.Fine
open Front Chunk
open CoarseStage (crossing best limit)
open FinalShared (dynName)
variable {S : Launches} {x : Batch} {t : S.Thread} {i j c m : Nat} {r : Record}
  {a : Candidate} {s : Told} {p : Plan}

def Trace.outputAt (d : Fine.Trace) (x : Batch) (t : S.Thread) :=
  (d.beforeExit x t).count + (readSteps x t.2.1.val + 9)

namespace Check
private theorem candidate_not (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ a.events x t c j) (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · simp only [indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact read h
      exact ballot h
    exact publish hu hr h
  cases List.mem_singleton.mp hr
  exact barrier h

private theorem maximum_not (hr : (i,r) ∈ maximumEvents x t c j s) (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact gather hr h
      cases List.mem_singleton.mp hr
      have := h.shared
      omega
    cases hr
  cases List.mem_singleton.mp hr
  exact barrier h

private theorem fallback (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (fallbackPlan p x t c a s).events) (h : Check t r) : (i,r) ∈ p.events := by
  unfold fallbackPlan at hr
  split at hr
  · simp only [Plan.mem_add] at hr
    rcases hr with (hr|⟨_,hr,_⟩)|⟨_,hr,_⟩
    · exact hr
    · exact (candidate_not hu hr h).elim
    exact (maximum_not hr h).elim
  rcases Plan.mem_add.mp hr with hr|⟨_,hr,_⟩
  · exact hr
  simp only [hitEvents,indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (read h).elim
  exact (barrier h).elim

private theorem exit_record (hr : (i,r) ∈ exitEvents x t j m s) (h : Check t r) :
    t.2.2.val = 0 ∧ i = j+readSteps x t.2.1.val+9 ∧ r = tokenWrite x t := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · simp only [indexRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact (barrier h).elim
      exact (read h).elim
    split at hr
    · cases List.mem_singleton.mp hr
      exact (read h).elim
    cases hr
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact (arguments hr h).elim
      exact ⟨by assumption,Prod.mk.inj (List.mem_singleton.mp hr)⟩
    cases hr
  cases List.mem_singleton.mp hr
  have h := h rfl (by simp [Raw.Local])
  simp [IndexWrite] at h

def Action (d : Fine.Trace) (x : Batch) (t : S.Thread) (i : Nat) (r : Record) : Prop :=
    (t.2.2.val = 0 ∧ i = d.coarse.second-4 ∧
      r = writeVec (AllReduce.sharedVec t.1.val t.2.1.val dynName 2048 4 2) .weak 4
        [x.vocab,best x t.2.1.val (limit x t.2.1.val)]) ∨
    ∃ c k z v, crossing x t.2.1.val = some c ∧
      i = (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y).count+k ∧
      k < minSteps x t c - 1 ∧ index x t.2.1.val ≤ z ∧ z < 4096*(c+1) ∧ r = takeMin t z v

theorem cases {d : Fine.Trace} (fit : d.Fits x t) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (d.plan x t).events) (h : Check t r) :
    Action d x t i r ∨ (t.2.2.val = 0 ∧ i = d.outputAt x t ∧ r = tokenWrite x t) := by
  rcases Plan.mem_add.mp hr with hr|⟨k,hr,eq⟩
  · left
    unfold Fine.Trace.beforeExit at hr
    dsimp only at hr
    split at hr
    · rcases Plan.mem_add.mp hr with hr|⟨_,hr,_⟩
      · exact .inl (coarse fit.coarse hr h)
      cases List.mem_singleton.mp hr
      exact (read h).elim
    next c hc =>
      rcases Plan.mem_add.mp (fallback hu hr h) with hr|⟨k,hr,eq⟩
      · exact .inl (coarse fit.coarse (beforeMin hu hr h) h)
      rcases Proposals.cases hc hu hr with ⟨_,rfl⟩|⟨_,lt,z,v,hz,hz',eq'⟩
      · exact (barrier h).elim
      exact .inr ⟨c,k,z,v,hc,eq,by simpa only [zero_add] using lt,hz,hz',eq'⟩
  obtain ⟨hz,rfl,rfl⟩ := exit_record hr h
  exact .inr ⟨hz,by simpa only [Trace.outputAt,zero_add] using eq,rfl⟩

end Check

open private heap from Kernels.SpeculativeTree.ChunkStorage in
theorem IndexWrite.cases {d : Fine.Trace} (fit : d.Fits x t) (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (d.plan x t).events) (h : IndexWrite r) : Check.Action d x t i r := by
  apply (Check.cases fit hu hr (fun _ _ => h)).resolve_right
  rintro ⟨_,_,rfl⟩
  obtain ⟨st,hs,a,ha,hit⟩ := Check.touch h
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact heap hit

end Lachesis.SpeculativeTree.Fine
