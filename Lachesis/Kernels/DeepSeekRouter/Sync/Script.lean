import Kernels.DeepSeekRouter.Survey
import Kernels.DeepSeekRouter.Election
import Kernels.DeepSeekRouter.Sync.BarIndex

/-! # Kinds of collective slots in the two launches

The ordinal here counts all full-mask meetings. Some end at the warp
wait. Others continue to a CTA barrier, a cluster release or a cluster
wait. The final three slots in the second grid depend on whether a
warp elected the total's writer. -/

namespace Lachesis.Router
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {test : Record → Prop} {P : H.Prefix t test}
    {i j m n pc x : Nat} {u : Told} {r : Record} {rs : Actions}

namespace Meet

inductive Tail
  | warp
  | cta
  | arrive (round : Nat)
  | wait (round : Nat)
  deriving DecidableEq

def Tail.record (t : S.Thread) (m : Nat) (r : Record) : Tail → Prop
  | .warp => ∃ pc x v, r = Dispatch.ballot (S:=S) t m pc x v ∨
      r = (Dispatch.ballot (S:=S) t m pc x v).fail
  | .cta => ∃ pc v, r = Dispatch.barrier (S:=S) t m pc v
  | .arrive d => ∃ pc v, r = Cluster.arrive (S:=S) t m pc d v
  | .wait d => ∃ pc v, r = Cluster.wait (S:=S) t m pc d v

def Mark (P : H.Prefix t test) (m : Nat) (k : Tail) : Prop :=
  ∃ i pc x v, Visit P i m pc x v ∧ k.record (S:=S) t m (P.recd i)

theorem Mark.of_path {k : Tail} (w : P.toTrack.Path 0 n rs) (mem : (i,r) ∈ rs)
    (name : Named (S:=S) t m pc x u r) (ok : test r)
    (shape : k.record (S:=S) t m r) : Mark P m k := by
  refine ⟨i,pc,x,u,visit_of w mem name ok,?_⟩
  rwa [(w.record mem).2.2]

theorem Tail.is_barrier {k : Tail} (h : k.record (S:=S) t m r)
    (eq : r = Dispatch.barrier (S:=S) t n pc u) : k = .cta := by
  have len : r.own.length = 4 := by rw [eq]; rfl
  cases k with
  | cta => rfl
  | warp => obtain ⟨_,_,_,rfl|rfl⟩ := h <;> cases len
  | arrive | wait => obtain ⟨_,_,rfl⟩ := h; cases len

end Meet

namespace Producer

def action (m : Nat) : Tail := if m = 6 then .cta else .warp

theorem Election.mark {T : Tracks H} (E : Election T)
    (ht : t.1.val = 0) (hm : m < rounds t) : Mark (T t) m (action m) := by
  let d := E.laneTrace t ht
  apply Mark.of_path (E.path t ht).path (d.has_meet H ht m hm) (d.named m) (d.allowed m)
  unfold action Trace.meetRecord
  split
  · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,_,.inl rfl⟩

end Producer
end Lachesis.Router
