import Kernels.MoeDispatch.Send.Payload
import Kernels.MoeDispatch.Send.Route
import Kernels.MoeDispatch.Send.Guard
import Kernels.MoeDispatch.Send.Table

/-! # A dispatch block

An empty rank participates in the exchange without touching a row.
Otherwise all lanes finish routing and preloading before the destination
barrier. A second barrier joins all transfers before the done counter. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

structure Batch where
  lane : Lane
  inputs : Inputs
  destinations : Told
  ptr : Nat → VectorRead
  copied : Told

def Batch.empty : Batch := ⟨idle,.empty,.all,fun _ => ⟨.all,.all⟩,.all⟩

def Batch.sourceAt (a : Batch) (i u m : Nat) := a.lane.routeEnd i u m+15+laneStep u
def Batch.gate (a : Batch) (i u m : Nat) := sourceEnd (a.sourceAt i u m) u+1
def Batch.sent (a : Batch) (i u m : Nat) := fanEnd (a.gate i u m) u a.ptr
def Batch.triggerAt (a : Batch) (i u n m : Nat) :=
  if n=0 then i else a.sent i u m+1

def beforeDone (n u : Nat) := if n=0 then 0 else firstMeet u+2

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 (Router.PairSupplied (S:=S) t.1))}
    {i j r n z u m : Nat}

noncomputable def Batch.records (a : Batch) (t : S.Thread) (C : Calls) (i j r n u z : Nat) :=
  if n = 0 then [] else
    a.lane.records (S := S) t C i j r z u ++
    widthReads (S:=S) t.1 (a.lane.routeEnd i u (C.slots j)) ++
    preload (S:=S) t.1 C (a.sourceAt i u (C.slots j)) j r z u a.inputs ++
    [(a.gate i u (C.slots j),barrier (S := S) t (firstMeet u) Site.destinations a.destinations)] ++
    fan (S:=S) t (a.gate i u (C.slots j)) u a.inputs a.ptr ++
    [(a.sent i u (C.slots j),barrier (S := S) t (firstMeet u+1) Site.copied a.copied)]

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem batch (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (hz : z < max n 1)
    (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 256) (w : T.Walk i i (if n=0 then Site.dispatchTrigger else 20) 0
      (row (C.tensor j r 2) (C.slots j) n r u z) []) :
    ∃ a : Batch, T.Walk i (a.triggerAt i u n (C.slots j)) Site.dispatchTrigger (beforeDone n u)
      (args n r u) (a.records (S := S) t C i j r n u z) := by
  have h := H.kernel_text t hk
  by_cases zero : n = 0
  · refine ⟨Batch.empty,?_⟩
    rw [ite_eq_left zero] at w
    simp only [Batch.triggerAt,Batch.records,beforeDone,zero,↓reduceIte] at w ⊢
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_right zero] at w
  have ha := open_pairs (S:=S) t.1
  obtain ⟨a,w⟩ := route H hk hj hr hn ha arg (by omega) hu w
  have g := guard_widths H hk arg w.resume
  have l := assign h hu g.resume
  obtain ⟨x,q⟩ := source H hk hj hr (by omega) ha arg hu l.resume
  have w := ((w.join g).join (l.join q)).alu (ns:=[u,241]) (w:=ind (241 < u))
    h rfl rfl rfl rfl rfl (by rw [a_gtu,Nat.mod_eq_of_lt (show u < 2^32 by omega)]; rfl)
  obtain ⟨v,w⟩ := w.barSync h rfl rfl ha.meet
  obtain ⟨b,q⟩ := distribute H hk hu w.resume
  obtain ⟨d,p⟩ := (w.join q).barSync h rfl rfl ha.meet
  refine ⟨⟨a,x,v,b,d⟩,?_⟩
  rw [Batch.triggerAt,beforeDone,Batch.records,ite_eq_right zero,ite_eq_right zero,ite_eq_right zero]
  exact p.keep (args n r u) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.batch
