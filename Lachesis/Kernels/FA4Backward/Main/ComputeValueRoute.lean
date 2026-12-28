import Kernels.FA4Backward.Main.ComputeValueHandshake
import Kernels.FA4Backward.Main.ComputeValuePosters
import Kernels.FA4Backward.Main.ComputeValueFlushed
import Kernels.FA4Backward.Main.ComputeValueListens

/-! # The tensor-store route from either CTA to the paired issuer -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Pulse Issuer

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {t u : S.Thread} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat}
  {i d j k n : Nat} {x : Product t} {read : Nat → Nat}

theorem via (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (p : Producer D) (placed : C.Placed p)
    (h : Elected D H t b) (rank : block p.t = block t+j) (hj : j < 2)
    (hd : d < 2) (test : Series D t (announcement d) read (p.i+1))
    (after : (Main.actions D t)[read (p.i+1)+1]? = some Issuer.after)
    (hit : (Issuer.products D t)[k]? = some (.mma x))
    (prior : read (p.i+1)+1 < site D t k) :
    Route H p.t (C.pos p (p.tensorSite d)) t (b (site D t k)) := by
  obtain ⟨v,⟨same,el⟩,_⟩ := p.active.leader_unique
  have hv : Active D v := ⟨same.1.symm.trans p.active.launch⟩
  have hw := And.intro p.lo p.hi
  have hvw : 4 ≤ warp v ∧ warp v < 12 := same.2.2 ▸ hw
  have hvi : p.i < work D v := p.turn.trans_eq (work_eq D same.2.1)
  have dst : Pulse.base (block v) = block t := by
    have := h.even
    rw [Pulse.base,← same.2.1,rank]
    omega
  obtain ⟨a,f,wa,hf,na,af⟩ := flushed path all hc p placed d
  obtain ⟨r,hr⟩ := path.fence all hc hv (picked_first hvw hvi d)
  obtain ⟨s,hs⟩ := path.fence all hc hv (picked_second hvw hvi d)
  have left := elected_edge path all hc p.active same hw p.turn hd hf hr
  obtain ⟨g,hg,right⟩ := post_to_test path all hc hv h.active hvw hvi el dst
    h.even hs test after (Nat.lt_succ_self _)
  refine ⟨v,_,_,_,_,_,a,f,r,s,g,wa,hf,na,af,hr,hs,
    (path.emb hv).mono (Nat.lt_succ_self _),hg,?_,left,right⟩
  obtain ⟨_,_,run⟩ := (path.emb h.active).finish (Main.complete all hc h.active)
  obtain ⟨_,index⟩ := h.index
  rw [← h.active.align_mma run index (h.action hit)]
  exact run.mono prior

theorem route (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (p : Producer D) (placed : C.Placed p)
    (h : Elected D H t b) (rank : block p.t = block t+j) (hj : j < 2)
    (turn : p.i < work D t) (hi : i < 8) (x : Grad) :
    Route H p.t (C.pos p (p.tensorSite (if x = .v then 0 else 1))) t
      (b (site D t (if x = .v then dvAt p.i i else dkAt D t p.i i))) := by
  split
  · obtain ⟨after,prior⟩ := h.selected.listen72 turn i
    exact via (d:=0) path all hc p placed h rank hj (by decide)
      (seen72 ⟨h.role,h.even⟩ turn) after (dv_at h.elect turn hi) prior
  obtain ⟨after,prior⟩ := h.selected.listen88 turn i
  exact via (d:=1) path all hc p placed h rank hj (by decide)
    (seen88 ⟨h.role,h.even⟩ turn) after (dk_at h.elect turn hi) prior

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.route
