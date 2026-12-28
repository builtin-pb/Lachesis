import Kernels.FA4SplitContext.InputCorr

/-! # The loads at the end of correction use shared memory -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix Corr.Fix.Block
variable {B : Block c} {k : KLaunch} {tid : Nat} {Z : Packed} {F : Final}

theorem fixLog : Range c p t (B.putLog k tid u F) := by
  unfold putLog
  split <;> simp only [nil,cons,logStore,true_and]

theorem fixEmit : Range c p t (B.emit k tid u j Z) := by
  simp only [Block.emit,Block.stripe,append,cons,nil,pairOutStore,true_and]

theorem fixLater : Range c p t (B.later k tid u j Z) := by
  unfold Block.later
  split
  · exact fixEmit
  exact nil

theorem fixDistribution : Range c p t (B.distribution k t.2.1.val tid u Z) := by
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

theorem fixStep : Range c p t (B.stageOut k t u F Z) := by
  simp only [stageOut,stats,append,cons,nil,test,post,smem,fence,named,
    fixPublish,fixDistribution,true_and]

theorem fixHand {winner} : Range c p t (Corr.Fix.handoff (S.prog.env t)
    (shared t.2.1.val) winner b) := by
  unfold Corr.Fix.handoff Corr.Fix.pickup Corr.Fix.closing
  split <;> simp only [append,cons,nil,test,post,quad,meeting,named,leave,true_and]

theorem fixIdle (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Corr.Fix.standby c p f t) := by
  simp only [Corr.Fix.standby,Corr.Fix.closing,append,cons,nil,setup,fixScan H ht,named,leave,true_and]

theorem fixTrace (H : History c S p f a) (ht : t.1.val=1) {A Y W} :
    Range c p t (B.trace p f t A Y W) := by
  rw [separate]
  simp only [earlyActions,Block.ending,logs,append,cons,setup,fixStart H ht B.hb,
    fixSeries,fixStep,post,fixLog,fixHand,true_and]

end Lachesis.FA4SplitContext.Tile.Input
