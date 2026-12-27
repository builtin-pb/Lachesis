import Kernels.MoeDispatch.Exchange.Transfer
import Kernels.MoeDispatch.Done.Election

/-! # The GPU acquire of the elected block collects all the releases

The winner's own increment reaches its acquire in program order. Each
other block is earlier in the coherence chain of release increments.
The final atomic read heads the acquire pattern on behalf of all of them.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r z : Nat} {u t : S.Thread} {gpu a b : H.E}
    (B : D.Counter) (hr : r < 8)
include B hr

private theorem acquired {q k}
    (ha : Increment H j r At.done .release a)
    (hb : Increment H j r At.done .release b)
    (co : H.X.co a b)
    (hf : H.X.ev gpu = .own u q k (.fence (.thread .acquire .gpu)))
    (po : H.X.po b gpu) : H.X.BasePath a gpu := by
  have chain := CountedOver.chain H.ok ((B.doneWord hr).counted j) a (mem_adds.mpr ha)
    b (mem_adds.mpr hb) co
  have obs : H.X.Obs a b := .inr ⟨chain,ha.strong hb⟩
  obtain ⟨t,_,_,it,_,ea⟩ := ha
  obtain ⟨v,_,_,iv,_,eb⟩ := hb
  obtain rfl : v = u := by simpa [thOf,eb,hf] using po_thread po
  have dev : H.X.deviceOf a = H.X.deviceOf gpu := by
    rw [H.own_device ea,H.own_device hf,it,iv]
  have rel : H.X.rel a := by simp [rel,acc?,ea,Op.rel]
  have sa : H.X.scope? a = some .gpu := by simp [scope?,acc?,ea,Op.scope?]
  have sf : H.X.scope? gpu = some .gpu := by rw [scope?,hf]
  have nr : ¬H.X.Reads gpu := by simp [Reads,acc?,hf]
  have head : H.X.HeadsAcquire b := by
    simp only [HeadsAcquire,acc?,eb,Option.mem_def,Option.some.injEq,exists_eq_left']
    exact ⟨rfl,by intro h; cases h⟩
  have strong : H.X.MorallyStrong a gpu := by
    refine ⟨.inr ⟨by simpa only [ScopeIncludes,sa] using dev,
      by simpa only [ScopeIncludes,sf] using dev.symm⟩,(proxy_own ea).trans (proxy_own hf).symm,?_⟩
    intro _ mem
    rcases mem with rd|wr
    · exact (nr rd).elim
    simp [Writes,acc?,hf] at wr
  have sync : H.X.Sync a gpu := by
    refine ⟨.inr ⟨a,b,⟨rel,.inl rfl⟩,obs,head,?_,.inr ⟨?_,po,.inl nr⟩⟩,strong,?_⟩
    · rw [acq,hf]; rfl
    · simp [Exec.strong,scope?,acc?,eb,Op.scope?]
    · rintro rfl; rw [hf] at ea; cases ea
  exact .single (sync.edge (by simp [IsRestrictedFence,ea]) (by simp [IsRestrictedFence,hf]))

theorem last (hj : j < C.count) (live : C.rows j r ≠ 0) (win : D.Last j r z)
    {hu : u.1.val/8%6 = 1}
    (winnerLane : u.1.val = Dispatch.launch j 1 r ∧ u.2.1.val = z ∧ u.2.2.val = 0)
    (hGpu : H.X.ev gpu = .own u (u,Finish.shuffleAt (D.plan u hu).triggerAt (C.rows j r) 0+5)
      0 (.fence (.thread .acquire .gpu)))
    {hk : t.1.val/8%6 = 1} (tidx : t.1.val = Dispatch.launch j 1 r) (tzero : t.2.2.val = 0) :
    ∃ e, AtStep H t ((D.plan t hk).triggerAt+9) 0 e ∧ H.X.BasePath e gpu := by
  obtain ⟨v,hv,b,iv,block,lane,step,rank,full⟩ := B.maximum hr hj live win
  obtain rfl : u = v := thread_ext (winnerLane.1.trans iv.symm)
    (winnerLane.2.1.trans block.symm) (winnerLane.2.2.trans lane.symm)
  obtain ⟨bInc,be,_⟩ := arrival (D := D) (hk := hu) hr iv lane live step
  have po := H.po be hGpu (.inl (by unfold Finish.shuffleAt; split <;> omega))
  have bound := (H.kernel_dims t hk).1
  rw [show t.1.val/48 = j by unfold Dispatch.launch at tidx; omega,
    show t.1.val%8 = r by unfold Dispatch.launch at tidx; omega] at bound
  obtain ⟨v,ok,idx,eq,first,a,arr⟩ := B.represented hr (z := t.2.1.val) (by omega) full
  obtain rfl : t = v := thread_ext (tidx.trans idx.symm) eq.symm (tzero.trans first.symm)
  obtain ⟨aInc,_,_⟩ := arrival (D := D) (hk := hk) hr tidx tzero live arr
  refine ⟨a,arr,?_⟩
  rcases (B.doneWord hr).earlier_ticket aInc bInc (rank.trans full.symm) with rfl|co
  · exact (CausalPo.ordinary po (by simp [tcgen05,be]) (by simp [tcgen05,hGpu])).base
  exact B.acquired hr aInc bInc co hGpu po

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.last
