import Kernels.DeepSeekRouter.Assemble
import Kernels.DeepSeekRouter.Clean
import Kernels.DeepSeekRouter.Refine
import Kernels.DeepSeekRouter.Scan.Replay
import Kernels.DeepSeekRouter.Cluster.Pack
import Kernels.DeepSeekRouter.Cluster.Visible
import Kernels.DeepSeekRouter.Cluster.Strong
import Kernels.DeepSeekRouter.Cluster.Completed

/-! # One precise walk for each lane

The old cut may be inside a pending collective. Keep the original
endpoint for a run with no possible next step. Otherwise any issued
tail suffices. -/

namespace Lachesis.Router.Cluster.Watch.Inputs
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {D : Watch H} {V : Values A.ℓ} {weight : Nat → Nat}
    (C : D.Inputs V weight) (supply : FromStores D)

include C supply

theorem walk (ht : t.1.val = 1) {y : Flow.State} (tail : (D.path t).Tail y) :
    ∃ (U : H.Prefix t (Demand V t)) (R : Trace t V weight) (n : Nat),
      U.Clear ∧ U.Tail y ∧ n ≤ 2^26 ∧
      U.toTrack.Walk 0 n (S.prog.env t).code.length (counterMeet t+3) [] R.events := by
  let L := D.view t ht
  obtain ⟨U,keeps,out,head⟩ := L.toPublisher.replay V tail (C.pub t ht).lt.le
  have clear := D.clear_replay V C.counts supply ht U keeps
  have allowed := Demand.meetings t V
  obtain ⟨s,good,front⟩ := sheet H ht allowed.toGates allowed.scans L.d head.resume
  have exactScan := Demand.exact_scan H ht good
  obtain ⟨j,ys,z,facts,bound,zgood,middle,last⟩ := strong H ht allowed exactScan good front
  obtain ⟨R,_,_,_,_,_,_,events⟩ := Trace.pack H.contract V weight L.first L.block j
    good exactScan facts (C.active t ht) (z:=z) (fun act valid =>
      ⟨C.owns t ht,Demand.preferred (zgood act valid).1
        (Demand.base_bound H.contract V (limits H ht).1 valid),(zgood act valid).2⟩)
  refine ⟨U,R,endAt t A.ℓ L.d j,clear,out,(endAt_bound _ _ _ _).trans bound,?_⟩
  rw [events]
  exact ((head.toWalk.join front.toWalk).join middle.toWalk).join last

theorem seen (t : S.Thread) (ht : t.1.val = 1) :
    ∃ R : Trace t V weight, Seen H t R.events := by
  obtain ⟨_,tail⟩ := (D.path t).suffix
  obtain ⟨U,R,_,clear,_,_,walk⟩ := C.walk supply ht tail
  exact ⟨R,Seen.of_clear D.frame clear walk.path (U.upper walk)⟩

theorem complete (exit : ∀ u : S.Thread, u.1.val = 1 → ∃ q k e, H.X.ev e = .own u q k .exit)
    (t : S.Thread) (ht : t.1.val = 1) :
    ∃ R : Trace t V weight, Complete H R ∧ Seen H t R.events := by
  obtain ⟨_,tail⟩ := (D.path t).suffix
  obtain ⟨U,R,_,clear,_,_,walk⟩ := C.walk supply ht tail
  have eq := (U.full_length clear walk (exit t ht)).2
  refine ⟨R,?_,Seen.of_clear D.frame clear walk.path eq.le⟩
  intro i r mem
  obtain ⟨_,lt,atStep⟩ := walk.path.record mem
  exact (U.agree i (lt.trans_eq eq.symm)).trans (congrArg some atStep)

end Lachesis.Router.Cluster.Watch.Inputs
