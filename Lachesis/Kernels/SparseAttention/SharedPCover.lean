import Kernels.SparseAttention.SharedPLane
import Kernels.SparseAttention.SharedPTypes
import Kernels.SparseAttention.SharedOAddress
import Kernels.SparseAttention.MemoryHigh

/-! # Every contested P access has a role and a tile -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {c z : Nat} {e : H.E}

theorem actualShared (clock : Bank.Clock H) (bad : ¬Safe (sm c z))
    (hm : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) (hn : ¬H.X.IsInit e) :
    ∃ t i r s tick, Actual H e t i r s tick := by
  obtain ⟨t,i,r,hr,at_⟩ := locate hm hn
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,x,path,node⟩ := script.locate at_.past hr at_.nonempty
  obtain rfl := node.2.2.1.symm
  rcases classify H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node with quiet|site
  · exfalso
    apply bad
    cases at_ with
    | own he ho =>
      obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp ho
      exact quiet.own _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _
        (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hit)
    | unit he _ ho eq =>
      obtain ⟨_,hs,hx⟩ := Option.bind_eq_some_iff.mp ho
      apply (quiet.unit _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)).1
      rw [← eq.fp.1]
      simpa [Exec.In,Exec.fp,he] using hit
  · exact ⟨_,_,_,_,_,hr,at_,site,fun _ tick => ⟨_,_,_,_,_,path,hr,node,tick⟩,prior clock path,entered path⟩

namespace Publication

theorem cover (clock : Bank.Clock H) (lo : 221184 ≤ z) (hi : z < 229376)
    (hm : H.X.IsMemOp e) (hit : H.X.In e (sm c z)) (hn : ¬H.X.IsInit e) :
    ∃ m, Use H c z e m := by
  obtain ⟨t,i,r,s,tick,event⟩ := actualShared clock
    (fun safe => by have := safe _ _ rfl; omega) hm hit hn
  rcases event.high clock hit lo hi with ⟨hw,_,w,p,I,v,site⟩|
      ⟨w,p,I,j,u,a,hw,el,v,hj,_,_,rfl,ev,probs,body⟩
  · have prev := event.prior
    cases site.byte (row_lt H.setup v (H.setup.cta t)) event.occurs event.recd hit with
    | prob hj ha word => exact ⟨_,.write ⟨⟨v,hj,hit⟩,hw,ha,word,prev⟩⟩
    | chunk ha hv _ pos _ _ =>
      have := (chunk_byte hw ha hv pos).bounds
      omega
    | send ha ht _ _ pos _ _ =>
      obtain ⟨_,_,at_⟩ := send_byte ht ha pos
      have := at_.bounds
      omega
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp probs
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    exact ⟨_,.load (a := a) ⟨⟨v,hj,hit⟩,⟨hw,el⟩,(sm_eq eq).1,
      source event.occurs event.recd ev body,event.prior,event.enter⟩⟩

end Publication
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Publication.cover
