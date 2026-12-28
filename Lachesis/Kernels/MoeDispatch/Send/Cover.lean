import Kernels.MoeDispatch.Send.Access
import Kernels.MoeDispatch.Send.Grid
import Kernels.MoeDispatch.Send.Scatter
import Kernels.MoeDispatch.Launch.Observe
import Kernels.MoeDispatch.Finish.Classify
import Kernels.MoeDispatch.Combine.Control

/-! # Project the dispatch schedule onto the global allocations -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {ht : t.1.val/8%6 = 1} {i k d v a : Nat} {e : H.E}

private theorem quad_get (x : VectorRead) {b : Nat} (hb : b < 4) :
    (quad x)[b]? = some (x.get b) := by interval_cases b <;> rfl

theorem scatter_access (hn : Row (S:=S) C t) (hd : d < 4) (hv : Owns d t.2.2.val v)
    (ha : a < 8) (go : ¬skip ((D.plan t ht).a.ptr a))
    (obs : H.Seen t ((D.plan t ht).storeStep v a) k e
      (vectorStore (S.prog.env t) ((pointer ((D.plan t ht).a.ptr a)+byteAt t.2.2.val v)%2^64)
        (quad ((D.plan t ht).a.inputs.atVec v)))) :
    D.Access t ht ((D.plan t ht).storeStep v a) k e := by
  obtain ⟨x,hx,_⟩ := obs.event
  obtain ⟨f,read⟩ := D.loaded (ht:=ht) hn hv ha hx (by unfold Plan.storeStep; omega)
  obtain ⟨w,idx,blk,rfl⟩ := H.send_lane ht (u:=a) (by omega)
  have hw : w.1.val/8%6=1 := by rw [idx]; exact ht
  obtain ⟨hq,hy,eq⟩ := D.place hn hd hv ha read idx blk rfl hw go
  rw [eq] at obs
  obtain ⟨stage,b,hb,z,hz,ev⟩ := obs.write
  obtain rfl := Option.some.inj (hz.symm.trans (quad_get _ hb))
  exact .send (hw:=hw) hn idx blk ha hd hv hb rfl go rfl hq rfl hy stage ev

set_option maxHeartbeats 1500000 in
theorem access (hk : t.1.val/8%6 = 1) (h : H.Global t i k e) : D.Access t hk i k e := by
  obtain ⟨r,hr,hit⟩ := Combine.issued h
  obtain ⟨mem,obs⟩ := h.seen (D.aligned t hk) (D.plan t hk).walk
  obtain ⟨_,ev⟩ := h.1
  obtain rfl := Option.some.inj (((D.path t).agree _ ((D.aligned t hk).seen ev)).symm.trans hr)
  have visit := (D.plan t hk).find mem
  generalize (D.path t).recd i = recd at hit obs visit
  cases visit with
  | start | grid => exact (hit.empty rfl).elim
  | arg small => exact (arg_off hk hit small).elim
  | param => exact (hit.param (List.mem_of_getElem? (i:=1) (by rw [H.contract.call,hk]; rfl))).elim
  | @pair _ o v w =>
    have hp : pointers ∈ S.launches[t.1].d.params :=
      List.mem_of_getElem? (i:=1) (by rw [H.contract.call,hk]; rfl)
    obtain ⟨st,y,hs,hy,ev,mem⟩ := hit
    cases k with
    | succ => cases hs
    | zero =>
      obtain rfl := Option.some.inj hs.symm
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (Combine.Hit.param (o:=o) (n:=4) (v:=.num v) (t:=t) (H:=H) (k:=0)
          ⟨_,_,rfl,.head _,ev,mem⟩ hp).elim
      obtain rfl := List.mem_singleton.mp hy
      exact (Combine.Hit.param (o:=o+4) (n:=4) (v:=.num w) (t:=t) (H:=H) (k:=0)
        ⟨_,_,rfl,.head _,ev,mem⟩ hp).elim
  | id hn hu => exact .id hn hu obs.read1.1 obs.read1.2
  | vote => exact hit.ballot.elim
  | add hn hu won => exact .add hn hu won rfl hit.singleton.1 hit.singleton.2
  | q hn hu => exact .map hn hu (.inl ⟨rfl,rfl,rfl⟩) obs.write1.1 obs.write1.2
  | y hn hu => exact .map hn hu (.inr ⟨rfl,rfl,rfl⟩) obs.write1.1 obs.write1.2
  | scratchQ | scratchY | publish => exact hit.shared_write.elim
  | ready | copied => exact hit.barrier.elim
  | get hn hd hv =>
    obtain ⟨stage,b,hb,he⟩ := obs.read
    exact .source hn hd hv hb rfl stage he
  | dest => exact hit.shared.elim
  | put hn hd hv ha go => exact D.scatter_access hn hd hv ha go obs
  | finish mem => exact .finish (Finish.access hk hit mem)

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.access
