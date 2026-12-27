import Kernels.MoeDispatch.Send.Batch
import Kernels.MoeDispatch.Finish.Path

/-! # Dispatch, from admission through exit

Three paths suffice. The first is independent of all runtime replies.
The second transfers one row (zero on the empty path). The third
elects the last block and exchanges counts. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u : Nat}

def rowAt (k n : Nat) := gridAt (entry k) n

structure Plan (P : H.Prefix t (fun _ => True)) (j r n z u : Nat) where
  a : Batch
  last : Finish.Data
  enter : P.toTrack.Walk 0 (rowAt t.1.val n) (if n=0 then Site.dispatchTrigger else 20)
    0 (row (C.tensor j r 2) (C.slots j) n r u z)
    (admission t.1.val ++ beginGrid (S := S) t.1 (entry t.1.val) n)
  send : P.toTrack.Walk (rowAt t.1.val n) (a.triggerAt (rowAt t.1.val n) u n (C.slots j))
    Site.dispatchTrigger (beforeDone n u) (args n r u)
    (a.records (S := S) t C (rowAt t.1.val n) j r n u z)
  post : P.toTrack.Walk (a.triggerAt (rowAt t.1.val n) u n (C.slots j))
    (last.endStep (a.triggerAt (rowAt t.1.val n) u n (C.slots j)) n u)
    (S.prog.env t).code.length (last.meetings (beforeDone n u) u) []
    (last.records (S := S) t C (a.triggerAt (rowAt t.1.val n) u n (C.slots j))
      j r n u (beforeDone n u))

namespace Plan
variable (p : Plan P j r n z u)

def triggerAt := p.a.triggerAt (rowAt t.1.val n) u n (C.slots j)
def endStep := p.last.endStep p.triggerAt n u

noncomputable def records :=
  admission t.1.val ++ beginGrid (S := S) t.1 (entry t.1.val) n ++
  p.a.records (S := S) t C (rowAt t.1.val n) j r n u z ++
  p.last.records (S := S) t C p.triggerAt j r n u (beforeDone n u)

theorem walk : P.toTrack.Walk 0 p.endStep (S.prog.env t).code.length
    (p.last.meetings (beforeDone n u) u) [] p.records :=
  (p.enter.join p.send).join p.post

end Plan

theorem trace (P : H.Prefix t (fun _ => True)) (hk : t.1.val/8%6 = 1) :
    Nonempty (Plan P (t.1.val/48) (t.1.val%8) (C.rows (t.1.val/48) (t.1.val%8))
      t.2.1.val t.2.2.val) := by
  have ok : Open (S := S) t.1 (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
  have args := table H t.1 hk
  have start := P.beginAt (H.kernel_regs t hk)
  obtain ⟨hz,hu⟩ := H.kernel_dims t hk
  have step := H.contract.valid.step _ (H.contract.bound t.1)
  have bound := (step.2.2.1 (t.1.val%8) (by omega)).trans
    (step.2.1.trans H.contract.valid.room)
  have p := head H hk rfl rfl rfl rfl ok hz (by omega) start.resume
  obtain ⟨a,b⟩ := batch H hk rfl rfl rfl hz ok args hu p.resume
  obtain ⟨f,s⟩ := Finish.finish H hk rfl rfl rfl ok args hu b.resume
  exact ⟨a,f,start.join p,b,s⟩

end Lachesis.Dispatch.Send

namespace Lachesis.Dispatch.History
open Front
variable {S : Launches} {C : Calls}

structure Sends (H : History S C) where
  path : ∀ t, H.Prefix t (fun _ => True)
  aligned : ∀ t : S.Thread, t.1.val/8%6 = 1 → (path t).Aligned
  plan : ∀ t : S.Thread, t.1.val/8%6 = 1 →
    Send.Plan (path t) (t.1.val/48) (t.1.val%8) (C.rows (t.1.val/48) (t.1.val%8))
      t.2.1.val t.2.2.val

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.Send.trace
