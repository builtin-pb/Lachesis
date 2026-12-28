import Kernels.SpeculativeTree.FineSlotHistory

/-! # The proposals are numeric before any reader has issued

A single proposal already requires the CTA's second barrier. This gives
the sentinel. The same coherence induction as for the final read applies
to the proposals present so far, without requiring a winning proposal. -/

namespace Lachesis.SpeculativeTree.Fine.OnIndex
open Front Exec History
open FinalShared (dynName)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}
  {p : Plans H}

open private final_member from Kernels.SpeculativeTree.FineMinRead in
theorem numeric (h : OnIndex p t) (ht : t.1.val%3 = 2) {a i} (act : H.MinAction t a i) :
    ∃ v, H.X.wv a = .num v := by
  let x := calls (t.1.val/3)
  let d := p.within ht
  have ph : H.MinPhases t x d := h.phases ht
  obtain ⟨hr,hw,hf,ni⟩ := act.facts
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil (FinalShared.bytes t dynName 2048)
    (by simp [FinalShared.bytes,AllReduce.sharedBytes])
  obtain ⟨v,hk',hb',r|⟨j,q,s,c,hc,ord,lo,hi,he⟩⟩ :=
    ph.writes a l hw ni hl (by rwa [In,hf])
  · rw [Reads,acc?,r.2] at hr
    cases hr
  have hv : x.vocab ≤ 2097152 := (H.inputs t.1).chunks.2.2.2
  obtain ⟨u,hk,hb,hu⟩ := final_member H ht 0 (by decide)
  obtain ⟨a',arr,num,_⟩ := H.prior_arrival he (hk.trans hk'.symm) (hb.trans hb'.symm)
    (show 1 < H.barIndex v j by omega) (by simp [tcgen05,he])
  obtain ⟨j',_,bar,tag,_,ev⟩ := H.bar_arrival v arr
  have phase := tag.symm.trans num
  obtain ⟨fit,records,at1,_⟩ := ph.prior u hk hb a' j' 2 _ ev bar (.inl (by omega))
  have eq := at1 phase
  have lt : (d u).coarse.second-4 < j' := by have := fit.coarse.order;omega
  obtain ⟨z,hz⟩ := reset_written ev eq hu fit records hv
  have early := (H.barIndex_mono u lt.le).trans phase.le
  have up : H.Updates t x z (fun _ => True) := by
    refine ⟨⟨u,(u,(d u).coarse.second-4),0,?_⟩,?_⟩
    · simpa only [FinalShared.bytes,hk,hb] using hz
    intro w l hw ni hl hit
    obtain ⟨b,hk'',hb'',hp|hp⟩ := ph.writes w l hw ni hl hit
    · have same : b = u := AllReduce.thread_ext (congrArg Fin.val (hk''.trans hk.symm))
        (hb''.trans hb.symm) (hp.1.trans hu.symm)
      subst b
      exact .inl (reset_unique (records _ _ lt ((d u).reset_mem x hu)) hp.2 hz)
    obtain ⟨m,q,h,c,_,hm,hq,hbound,ha⟩ := hp
    refine .inr ⟨q,⟨b,(b,m),0,h,?_⟩,hq,hbound,?_,trivial⟩
    · simpa only [FinalShared.bytes,hk'',hb''] using ha
    refine H.bar_cause hz ha (hk.trans hk''.symm) (hb.trans hb''.symm) (by omega)
      (index_not_bar hz) (by simp [tcgen05,hz]) (by simp [tcgen05,ha])
      (by simp [proxy,hz]) (by simp [proxy,ha]) ?_
    simp [Exec.address,hz,ha,Ev.fp,FinalShared.bytes,hb,hk,hb'',hk'']
  obtain ⟨v,eq,_⟩ := Minimum.invariant up ht hv a (mem_mins.mpr ⟨i,act⟩)
  exact ⟨v,eq⟩

end Lachesis.SpeculativeTree.Fine.OnIndex
#print axioms Lachesis.SpeculativeTree.Fine.OnIndex.numeric
