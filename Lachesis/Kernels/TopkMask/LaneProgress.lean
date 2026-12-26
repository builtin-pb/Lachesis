import Kernels.TopkMask.LaneExit
import Kernels.TopkMask.LaneFirst

/-! # Reducing a stall to a least-ranked wait

Use the same admitted restriction for the completion test, the
first unfinished launch and the responses to its waiting events.
An answer there contradicts the failure of the wait's condition.
-/

namespace Lachesis.TopkMask
open Front Exec
variable {S : Launches}

theorem no_hang (hc : Contract S [text.program]) (ha : S.Admits [text.program])
    (ordered : Lane.Progress hc ha) : ¬S.prog.Hangs := by
  classical
  rintro ⟨runs,sched,E,X,D,R,hx,hang,clean,stop⟩
  have hi := Prog.Runs.of_post sched stop
  obtain ⟨_,_,_,_,G,hp,ok,blocked⟩ := id hang
  let H := History.done hc ha hi hx hang hp ok
  have fine : ¬G.Failed := by
    rintro ⟨e,t,r,k,he⟩
    exact clean e.val t r k e.property (hp.own_iff.mp he)
  have full (t : S.Thread) (done : ∀ e, X.thOf e = some t → D e) : X.Ended D t := by
    obtain ⟨_,run,last⟩ := stop t
    refine Lane.ended_of_done hc ha hi hx hang hp ok fine run ?_ done
    exact (last done).resolve_right fun ⟨_,_,_,_,_,he,_⟩ =>
      hx.noCancel (no_cancel ha) hi.1 _ _ _ _ he
  obtain ⟨κ,prev,later,peers,wait,held⟩ := Lane.first_launch H hi hx hang full
  obtain ⟨rank,answer⟩ := ordered hi hx hang hp ok fine κ prev later peers
  have choices : ∃ n b, ∃ t : S.Thread,
      t.1 = κ ∧ X.WaitsAt D b ∧ X.thOf b = some t ∧ rank b = n := by
    obtain ⟨b,t,hk,hw,ht⟩ := wait
    exact ⟨_,b,t,hk,hw,ht,rfl⟩
  obtain ⟨b,t,hk,hw,ht,eq⟩ := Nat.find_spec choices
  have responds := answer b t hk hw ht fun b' u hu hw' ht' => by
    rw [eq]
    exact Nat.find_min' choices ⟨b',u,hu,hw',ht',rfl⟩
  exact responds (blocked b hw (held b t hk hw ht))

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.no_hang
