import Kernels.FA4SplitContext.InputHealthSteps

/-! # Accepted actions of the correction group -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix Corr.Fix.Block
variable {B : Block c} {k : KLaunch} {tid : Nat} {Z : Packed} {F : Final}

theorem fixScan : Checked t (lead c p t) := by
  simp only [lead,Corr.Fix.scan,cons,append,read,fetches,rounds,adjust,named,post,true_and]

theorem fixStart : Checked t (cue c p t b) := by
  unfold cue Corr.Fix.choices Corr.Fix.prior
  split <;> simp only [append,cons,nil,fixScan,meeting,read,sizes,beginBars,post,named,true_and]

theorem scaled {vec} : Good t (rescaled e pc i fp vec j) := by
  rintro _ _ ⟨_,_,shape⟩ reply
  exact tc (t:=t) shape reply

theorem pairOutStore {fs} : Good t (pairOut pc fp fs i j) := by
  rintro _ _ rfl _
  exact .inl (by simp)

theorem logStore {allow} : Good t (Combine.store pc fp allow) := by
  rintro _ _ ⟨_,_,rfl⟩ _
  exact .inl (by simp)

theorem vecStore {fs allow} : Good t (write4 pc fs allow) := by
  rintro _ _ ⟨vs,_,rfl⟩ _
  left
  simp

theorem fixOne {A} : Checked t (Corr.Fix.one t A u) := by
  unfold Corr.Fix.one Corr.Fix.stage
  split <;> simp only [sweep,slab,tcRead,append,cons,nil,named,read,meeting,signal,
    tc,scaled,fence,tcDone,post,true_and]

theorem fixSeries {A} : Checked t (series t A j) := by
  induction j with
  | zero => exact nil
  | succ j ih => exact append.mpr ⟨fixOne,append.mpr ⟨fixOne,ih⟩⟩

theorem fixPublish : Checked t (Corr.Fix.publish t u F) := by
  refine append.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hx
    simp only [Corr.Fix.transfer,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> first | exact tc | exact vecStore
  simp only [cons,nil,tcDone,fence,named,true_and]

theorem fixLog : Checked t (B.putLog k tid u F) := by
  unfold putLog
  split <;> simp only [nil,cons,logStore,true_and]

theorem fixEmit : Checked t (B.emit k tid u j Z) := by
  simp only [Block.emit,Block.stripe,append,cons,nil,pairOutStore,true_and]

theorem fixLater : Checked t (B.later k tid u j Z) := by
  unfold Block.later
  split
  · exact fixEmit
  exact nil

theorem fixDistribution : Checked t (B.distribution k t.2.1.val tid u Z) := by
  simp only [distribution,append]
  iterate 7 refine And.intro ?_ fixLater
  constructor
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact two
  rw [firstRow]
  split
  · refine append.mpr ⟨?_,fixEmit⟩
    simp only [deferred,pickUp,cons,nil,two,true_and]
  exact nil

theorem fixStep : Checked t (B.stageOut k t u F Z) := by
  simp only [stageOut,stats,append,cons,nil,test,post,read,fence,named,
    fixPublish,fixDistribution,true_and]

theorem fixHand {winner} : Checked t (Corr.Fix.handoff (S.prog.env t)
    (shared t.2.1.val) winner b) := by
  unfold Corr.Fix.handoff Corr.Fix.pickup Corr.Fix.closing
  split <;> simp only [append,cons,nil,test,post,four,meeting,named,leave,true_and]

theorem fixIdle : Checked t (Corr.Fix.standby c p f t) := by
  simp only [Corr.Fix.standby,Corr.Fix.closing,append,cons,nil,setup,fixScan,named,leave,true_and]

theorem fixActive {A Y W} : Checked t (B.trace p f t A Y W) := by
  rw [separate]
  simp only [earlyActions,Block.ending,logs,append,cons,setup,fixStart,
    fixSeries,fixStep,post,fixLog,fixHand,true_and]

end Lachesis.FA4SplitContext.Tile.Input.Health
#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.fixActive
