import Kernels.FA4SplitContext.W15Election
import Kernels.FA4SplitContext.StreamClear
import Kernels.FA4SplitContext.StreamOrdinary
import Kernels.FA4SplitContext.StreamPhase
import Kernels.FA4SplitContext.StreamStall

/-! # Safety of an arbitrary issued prefix -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V

theorem defined (op) (acc : op ∈ H.X.acc? e) : op.2.defined := by
  obtain ⟨ni,mem⟩ := acc_mem acc
  obtain ⟨t,who,_⟩ := H.by_thread ni
  rcases H.three t with ht|ht|ht
  · exact (Prepare.sound V.F ht who).defined op acc
  · by_cases eq : H.X.fp e=[]
    · obtain ⟨⟨ho,_,hd⟩,_⟩ := V.empty ht who mem eq
      exact hd _ acc (fun rd => V.fed.value H.ok rd ho)
    obtain ⟨⟨κ,b⟩,hit⟩ := List.exists_mem_of_ne_nil _ eq
    change H.X.In e (κ,b) at hit
    rcases H.address_tag who hit with rfl|tag
    · exact V.ordinary ht who mem hit (.inl (by rw [H.graph.space];rfl)) V.fed op acc
    change κ=some t.1.val at tag
    rw [tag,ht] at hit
    rcases V.place ni mem hit with safe|⟨sp,_⟩
    · exact safe.defined V.fed ni mem hit op acc
    exact V.ordinary ht who mem hit (.inr sp) V.fed op acc
  exact (Combine.sound V.F V.supply V.U ht (V.all t) who).defined op acc

theorem valid : ¬H.X.Invalid := by
  rintro (⟨e,op,h,hn⟩|⟨a,b,co,next,obj,blind⟩|⟨e,l,hs,hl,local_⟩)
  · exact Bool.false_ne_true (hn.symm.trans (V.defined op h))
  · exact V.no_blind co next obj blind
  exact V.no_local hs hl local_

theorem correct : ¬H.X.Wrong := by
  rintro (race|⟨e,old⟩|phase|invalid|retry|⟨e,t,q,k,ev⟩)
  · exact V.no_race race
  · exact V.clean e old
  · exact V.no_phase phase
  · exact V.valid invalid
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_⟩ := retry
    exact H.no_request issued
  exact (V.health t).2 e q k ev

theorem safe : (∀ t,(H.runs t).length ≤ 479281) ∧ ¬H.X.Wrong ∧
    (S.prog.Complete H.runs → ¬H.X.Faulty) := by
  refine ⟨fun t => (V.health t).1,V.correct,?_⟩
  rintro done (wrong|outside|leak)
  · exact V.correct wrong
  · exact V.no_outside done outside
  exact V.clear done leak

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.safe

namespace Lachesis.FA4SplitContext
open Front

theorem launch_safe (S : Launches) (ha : S.Admits programs) (call : Contract S programs)
    : S.prog.Safe := by
  obtain ⟨c,p,f,a,hl,hd,hc⟩ := call
  constructor
  · refine ⟨479281,?_⟩
    intro runs hi E X he hx
    let H := History.of hc hl hd ha hi he hx
    have all : ∀ t, H.Present t := fun _ _ _ _ _ h => he.own_event h
    exact (Verification.of_election he (W15.election all)).safe
  intro hangs
  obtain ⟨σ⟩ := Stall.of_hangs hc hl hd ha hangs
  exact σ.impossible

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.launch_safe
