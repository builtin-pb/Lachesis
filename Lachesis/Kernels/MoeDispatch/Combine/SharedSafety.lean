import Kernels.MoeDispatch.Combine.ReadShared
import Kernels.MoeDispatch.Combine.Participants

/-! # Shared-memory safety in partial execution

Two stores to one byte are the very same event, even before other
warps reach the barrier. For a load, all lanes have reached it and
the unique store is visible. -/

namespace Lachesis.Dispatch.Combine
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {κ c b : Nat} {name : String} {e w : H.E} (R : Replay H route)

include R in
theorem Replay.shared_once (ready : H.Ready) (hc : κ/8%6 = 5)
    (ni : ¬H.X.IsInit e) (wr : H.X.Writes e)
    (he : H.X.In e (some κ,.byte name (some (c,none)) b))
    (nw : ¬H.X.IsInit w) (ww : H.X.Writes w)
    (hw : H.X.In w (some κ,.byte name (some (c,none)) b)) : e = w := by
  obtain ⟨pos,inj,_,valid,_⟩ := H.graph
  have key {f} (ni : ¬H.X.IsInit f) (wr : H.X.Writes f)
      (hit : H.X.In f (some κ,.byte name (some (c,none)) b)) :
      ∃ t : S.Thread, ∃ i s o n z j, j < n ∧ pos f = .own t i 0 0 ∧
        Deposit (S:=S) t C (route (κ/48) (κ%8) c) i s o n z ∧
        (some κ,Loc.byte name (some (c,none)) b) =
          (some t.1.val,Loc.byte s (some (t.2.1.val,none)) (o+j)) := by
    obtain ⟨t,i,k,ac,hk,ev,loc⟩ := H.local_access ni (.inr wr) hit
    have kt : t.1.val/8%6 = 5 := by rw [hk,hc]
    have early : R.Through := R.through ready
    obtain ⟨sh,cut,seen⟩ := early.sharing kt ev wr ⟨_,_,_,_,loc⟩
    obtain ⟨hx,rfl⟩ := sh.cta seen loc
    obtain ⟨s,o,n,z,d⟩ := sh.deposits
    have touch : Touch ((R.view t).recd i) := by
      obtain ⟨_,has⟩ := seen
      obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp has
      exact ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? ha,_,_,_,_,loc⟩
    let p := R.path t kt
    have live := (p.touch (cut.trans_le p.last) touch).1
    have here := d.on_path p live (d.votes R ready kt live ev)
    obtain ⟨m,l,key,nm,at_⟩ := Prog.own_name valid ev
    obtain rfl : i = m := (Prod.mk.inj key).2
    rw [ownAt,(R.view t).agree i cut,here] at at_
    cases l <;> simp [outputWord] at at_
    subst ac
    obtain ⟨j,hj,eq⟩ := sharedBytes.mem.mp loc
    exact ⟨t,i,s,o,n,z,j,hj,nm,by simpa [forThread,hk,hx] using d,eq⟩
  obtain ⟨_,_,_,_,_,_,_,h,p,d,eq⟩ := key ni wr he
  obtain ⟨_,_,_,_,_,_,_,h',p',d',eq'⟩ := key nw ww hw
  obtain ⟨rfl,rfl⟩ := d.unique d' h h' (eq.symm.trans eq')
  exact inj (p.trans p'.symm)

include R in
theorem Replay.shared_source (ready : H.Ready) (hc : κ/8%6 = 5)
    (ni : ¬H.X.IsInit e) (rd : H.X.Reads e)
    (he : H.X.In e (some κ,.byte name (some (c,none)) b)) :
    ∃ w z, ¬H.X.IsInit w ∧ H.X.Writes w ∧ H.X.In w (some κ,.byte name (some (c,none)) b) ∧
      H.X.wv w = .num z ∧ H.X.Cause w e ∧ w ≠ e := by
  obtain ⟨t,i,k,ac,hk,ev,loc⟩ := H.local_access ni (.inl rd) he
  have kt : t.1.val/8%6 = 5 := by rw [hk,hc]
  have cut := (R.aligned ready kt).seen ev
  have share : Share ac.fp := ⟨_,_,_,_,loc⟩
  obtain ⟨hn,lt,_,z,exp,rfl⟩ := (R.path t kt).read_shared cut ev rd share
  have early : R.Through := R.through ready
  have all := early.arrived kt ev hn (lt.trans cut) lt
  obtain ⟨w,_,_,_,_,same,wr,nw,val,_,before,_⟩ := all.source early kt lt exp share ev
  refine ⟨w,z,nw,wr,by rw [In,same]; exact he,val,before,?_⟩
  intro eq
  rw [eq] at wr
  simp [Writes,acc?,ev,Op.writes] at wr

include R in
theorem Replay.shared_safe (ready : H.Ready) (hc : κ/8%6 = 5)
    (c : Nat) (name : String) (b : Nat) :
    ¬H.X.RaceAt (some κ,.byte name (some (c,none)) b) ∧
      H.X.FedAt (some κ,.byte name (some (c,none)) b) := by
  constructor
  · rintro ⟨w,e,ww,mem,nw,ne,wl,el,diff,weak,ab,_⟩
    rcases mem with read|write
    · obtain ⟨f,_,nf,wf,fl,_,before,_⟩ := R.shared_source ready hc ne read el
      exact ab ((R.shared_once ready hc nf wf fl nw ww wl) ▸ before)
    exact ne_of_conflict ww nw diff weak (R.shared_once ready hc nw ww wl ne write el)
  intro e w rd ne _ el ww wl
  obtain ⟨f,z,nf,wf,fl,val,before,diff⟩ := R.shared_source ready hc ne rd el
  by_cases nw : H.X.IsInit w
  · exact .inr (.inr ⟨f,wf,fl,H.ok.wf.co_init w f nw wf ⟨_,wl,fl⟩
      (fun eq => nf (eq ▸ nw)),diff,before⟩)
  exact .inl ⟨z,by rw [R.shared_once ready hc nw ww wl nf wf fl,val]⟩

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Replay.shared_safe
