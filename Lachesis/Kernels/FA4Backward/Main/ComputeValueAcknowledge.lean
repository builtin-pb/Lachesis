import Kernels.FA4Backward.Main.ComputeValueAlign
import Kernels.FA4Backward.Main.ComputeValuePages
import Kernels.FA4Backward.Main.ComputeValueNotify

/-! # Publication covers any log of the same multiply and tcLd

Align the commit at the issuing lane and the after-fence at the
recipient. Neither needs a choice of the same positions witness
as the numerical transfer. -/

namespace Lachesis.Backward.Main
open Front Setup Pulse Script

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t u : S.Thread} {p j k m i r : Nat} {l : List Record} {f g b : Nat → Nat}


theorem Pulse.Evidence.acknowledge (path : Evidence D H pos P)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Issuer.Elected D H t b) (hu : Active D u)
    (index : (schedule (actions D) (finish D) u).Positions u 0 (H.runs u) (actions D u) l g)
    (rank : block u = block t+j) (hj : j < 2)
    (s : Ticket D t p (block t+j) i 0)
    (dest : p ∈ [64,80,112,120,144,336])
    (post : Issuer.Completion D t r p i)
    (test : Series D u p f (i+1))
    (after : (actions D u)[k]? = some Issuer.after)
    (later : f (i+1) < k) (ready : k < m) :
    Issuer.Notice H P t (b (Issuer.site D t r)) u (g m) p i := by
  obtain ⟨_,left⟩ := h.index
  obtain ⟨_,_,first⟩ := (path.emb h.active).finish (Main.complete all hc h.active)
  obtain ⟨_,_,second⟩ := (path.emb hu).finish (Main.complete all hc hu)
  have sent := h.active.align first left post.2 (by
    rintro _ _ ⟨⟨_,rfl⟩,_⟩ q
    cases q.1)
  have crossed := hu.align second index after (by
    rintro _ _ ⟨rfl,_⟩ q
    rcases q.2 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)
      with ⟨_,_,_,_,eq⟩|⟨_,_,eq⟩ <;> cases eq)
  refine path.notice all hc hu rank hj (rank.symm ▸ s) h.even dest post.2 test after ?_ later ?_
  · rw [sent]; exact left.mono post.1
  rw [crossed]
  exact index.mono ready

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Pulse.Evidence.acknowledge
