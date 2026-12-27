import Kernels.MoeDispatch.Send.Payload
import Kernels.MoeDispatch.Send.Route
import Kernels.MoeDispatch.Send.Table

/-! # A dispatch block

An empty rank participates in the exchange without touching a row.
Otherwise the route and the four transfers are separated by a CTA
barrier. Another barrier joins all transfers before the done counter. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

structure Batch where
  lane : Lane
  destinations : Told
  bundle : Bundle
  copied : Told

def Batch.empty : Batch := ⟨idle,.all,fun _ _ => Copy.empty,.all⟩

def Batch.gate (a : Batch) (i u m : Nat) := a.lane.barAt i u m
def Batch.sent (a : Batch) (i u m : Nat) := a.bundle.pos u (a.gate i u m+1+12) 4
def Batch.triggerAt (a : Batch) (i u n m : Nat) :=
  if n=0 then i else a.sent i u m+1

def beforeDone (n u : Nat) := if n=0 then 0 else firstMeet u+2

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n z u m : Nat}

noncomputable def Batch.records (a : Batch) (t : S.Thread) (C : Calls) (i j r n u z : Nat) :=
  if n = 0 then [] else
    a.lane.records (S := S) t C i j r z u ++
    [(a.gate i u (C.slots j),barrier (S := S) t (firstMeet u) Site.destinations a.destinations)] ++
    Bundle.records (S := S) t C j r z u (a.gate i u (C.slots j)+1+12) a.bundle ++
    [(a.sent i u (C.slots j),barrier (S := S) t (firstMeet u+1) Site.copied a.copied)]

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem batch (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (hz : z < max n 1)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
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
  obtain ⟨a,w⟩ := route H hk hj hr hn ha arg (by omega) hu w
  obtain ⟨v,w⟩ := w.barSync h rfl rfl ha.meet
  obtain ⟨b,q⟩ := distribute H hk hj hr (z := z) (by omega) ha arg hu w.resume
  obtain ⟨d,p⟩ := (w.join q).barSync h rfl rfl ha.meet
  refine ⟨⟨a,v,b,d⟩,?_⟩
  rw [Batch.triggerAt,beforeDone,Batch.records,ite_eq_right zero,ite_eq_right zero,ite_eq_right zero]
  exact p.keep (args n r u) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.batch
