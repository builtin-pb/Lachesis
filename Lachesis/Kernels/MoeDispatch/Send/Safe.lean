import Kernels.MoeDispatch.Send.Resolve

/-! # All pairs touching dispatch shared memory -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
open AllReduce (sharedBytes)
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {κ c b : Nat} {name : String} {e f : H.E}

include D in
private theorem scratch (hk : κ/8%6 = 1) (other : name ≠ destName)
    (ni : ¬H.X.IsInit e) (write : H.X.Writes e)
    (mem : H.X.In e (some κ,.byte name (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ ht u v, t.1.val=κ ∧ t.2.1.val=c ∧ t.2.2.val < 8 ∧ u < 2 ∧
      b/4=t.2.2.val+8*u ∧ H.X.ev e=.own t (t,(D.plan t ht).mapStep+14+u) 0
        (.acc ⟨sharedBytes t.1.val t.2.1.val scratchName (4*t.2.2.val+32*u) 4,.write .weak v⟩) ∧
      v=(if u=0 then (D.plan t ht).a.lane.peer t.2.2.val else (D.plan t ht).a.lane.ticket t.2.2.val)%2^32 := by
  obtain ⟨t,ht,i,k,op,idx,he,m,loc⟩ := D.local_step hk ni (.inr write) mem
  cases loc with
  | scratchQ hu =>
    obtain ⟨s,hs,h⟩ := sharedBytes.mem.mp m
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at h
    exact ⟨t,ht,0,_,idx,by tauto,hu,by decide,by omega,he,rfl⟩
  | scratchY hu =>
    obtain ⟨s,hs,h⟩ := sharedBytes.mem.mp m
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at h
    exact ⟨t,ht,1,_,idx,by tauto,hu,by decide,by omega,he,rfl⟩
  | publish | read =>
    obtain ⟨_,_,h⟩ := sharedBytes.mem.mp m
    exact (other (Loc.byte.inj (Prod.mk.inj h).2).1).elim

include D in
theorem shared_safe (hk : κ/8%6 = 1) (c : Nat) (name : String) (b : Nat) :
    ¬H.X.RaceAt (some κ,.byte name (some (c,none)) b) ∧
    H.X.FedAt (some κ,.byte name (some (c,none)) b) := by
  constructor
  · rintro ⟨a,e,wa,re,na,ne,ma,me,hu,hat,nc,_,diff⟩
    rcases re with read|write
    · obtain ⟨t,ht,d,k,x,hn,hd,hx,he,_,_,_,_⟩ := D.table_read hk ne read me
      obtain ⟨w,idx,cta,lane⟩ := H.send_lane ht (u:=x) (by omega)
      obtain ⟨f,pub,cause,same⟩ := D.supplied hn hd hx he idx cta lane
      obtain rfl := D.only_publisher (by omega) pub _ (same.symm ▸ me) na wa ma
      exact nc cause
    by_cases dest : name=destName
    · subst name
      obtain ⟨t,ht,d,_,sm,_,pub,_⟩ := D.table_write hk na wa ma
      exact ne_of_conflict wa na hu hat (D.only_publisher sm pub _ ma ne write me).symm
    obtain ⟨t,ht,u,v,it,ct,st,ut,bt,ha,rfl⟩ := D.scratch hk dest na wa ma
    obtain ⟨w,hw,x,y,iw,cw,sw,uw,bw,he,rfl⟩ := D.scratch hk dest ne write me
    obtain rfl : t=w := thread_ext (it.trans iw.symm) (ct.trans cw.symm) (by omega)
    obtain rfl : u=x := by omega
    apply diff
    simp [SameWrite,WriteOnly,Reads,Writes,acc?,wv,fp,ha,he,Op.reads,Op.writes]
  · intro e a re ne _ me wa ma
    obtain ⟨t,ht,d,k,x,hn,hd,hx,he,_,_,_,_⟩ := D.table_read hk ne re me
    obtain ⟨w,idx,cta,lane⟩ := H.send_lane ht (u:=x) (by omega)
    obtain ⟨f,pub,cause,same⟩ := D.supplied hn hd hx he idx cta lane
    have mf : H.X.In f (some κ,.byte name (some (c,none)) b) := by rw [In,same]; exact me
    by_cases init : H.X.IsInit a
    · unfold Published at pub
      unfold Loaded at he
      have wf : H.X.Writes f := by rw [Writes,acc?,pub]; rfl
      exact .inr (.inr ⟨f,wf,mf,H.ok.wf.co_init a f init wf ⟨_,ma,mf⟩
        (by rintro rfl; exact not_init_own pub init),(by rintro rfl; simp [Writes,acc?,he,Op.writes] at wf),cause⟩)
    obtain rfl := D.only_publisher (by omega) pub _ mf init wa ma
    unfold Published at pub
    exact .inl ⟨_,by rw [wv,acc?,pub]; rfl⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.shared_safe
