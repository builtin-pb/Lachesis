import Kernels.DeepSeekRouter.Producer.Length
import Kernels.DeepSeekRouter.Producer.Scores
import Kernels.DeepSeekRouter.Producer.Publish
import Kernels.DeepSeekRouter.Producer.Groups
import Kernels.DeepSeekRouter.Producer.Gather
import Kernels.DeepSeekRouter.Producer.Network
import Kernels.DeepSeekRouter.Producer.Pass
import Kernels.DeepSeekRouter.Producer.Local
import Kernels.DeepSeekRouter.Producer.Normalize
import Kernels.DeepSeekRouter.Producer.Output

/-! # A complete producer lane

All step numbers are counts of instructions actually traversed. The
first warp also traverses the selection, normalization and store path.
All threads signal any dependents and then exit. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S:=S) t} {i j : Nat} {rs : Acts}

set_option maxHeartbeats 1700000 in
theorem decision (H : History g S a b) (ht : t.1.val = 0)
    (p : W T g i j 180 7 (routeRegs t) rs) :
    ∃ d : Decision g t, W T g i (flagsAt d.groups j + 10) 705 36 (routeRegs t)
      (rs ++ d.events a.ℓ j) := by
  obtain ⟨r,p⟩ := groups H ht p
  obtain ⟨z,p⟩ := gather H ht r p
  have p := network H ht z p
  have p := pass0 z.sorted p
  obtain ⟨l,p⟩ := pass H ht (.inl rfl) z.sorted z.fits p
  have p := pass4 _ _ z.fits p
  obtain ⟨h,p⟩ := pass H ht (.inr rfl) _ z.fits p
  have p := startProbes _ _ p
  obtain ⟨x,hx,p⟩ := probes H ht p
  obtain ⟨y,v,hv,p⟩ := sigmoid H ht hx p
  obtain ⟨s,rfl,p⟩ := butterfly p
  obtain ⟨w,hw,p⟩ := normalized H ht p
  have p := nullable H ht (weight H ht (packed H ht p))
  refine ⟨⟨r,z,l,h,x,hx,y,s,hv,w,hw⟩,?_⟩
  simp only [Decision.events,← List.append_assoc]
  exact p


theorem walk (H : History g S a b) (ht : t.1.val = 0) (start : T.state 0 = (S.prog.env t).start) :
    ∃ d : Trace g a.ℓ t, T.Walk 0 d.length (S.prog.env t).code.length (rounds t) [] d.events := by
  obtain ⟨s,hgr,p⟩ := scores H ht start
  obtain ⟨u,p⟩ := phase H ht s hgr p
  by_cases h : group t = 0
  · rw [ite_eq_left h] at p
    obtain ⟨v,p⟩ := decision H ht p
    obtain ⟨first,p⟩ := finish H ht p
    refine ⟨⟨u,fun _ => v,first⟩,?_⟩
    simp only [rounds,Trace.length,Trace.endAt,Trace.events,ite_eq_left h,dite_eq_left h]
    exact p
  · rw [ite_eq_right h] at p
    obtain ⟨first,p⟩ := finish H ht p
    refine ⟨⟨u,fun e => (h e).elim,first⟩,?_⟩
    simp only [rounds,Trace.length,Trace.endAt,Trace.events,ite_eq_right h,dite_eq_right h,List.append_nil]
    exact p

#print axioms walk
end Lachesis.Router.Producer
