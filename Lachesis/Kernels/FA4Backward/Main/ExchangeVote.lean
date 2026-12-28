import Kernels.FA4Backward.Main.ComputeValueResponse
import Kernels.FA4Backward.Main.LifeOpen

/-! # The two votes releasing dS storage and the local half of the +344 rendezvous -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Pulse

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {q : H.E} {i j k n p : Nat} {z : Val}

theorem received (path : Load.Evidence D H pos) (hu : Active D u)
    {sc : Scope} (near : sc = .cluster ∨ block t = block u)
    (ticket : Ticket D t p (block u) i k)
    (kind : stamp p (block u) k = .localRmw)
    (atSend : (actions D t)[sendAt D t p i k]? =
      some (.signal (sharedBytes (block u) p 8) sc .release 0))
    (ask : (plan D H pos).wait (.mb (block u) p) (i+1) q)
    (poll : H.X.ev q = .own u (u,n) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong .acquire .cluster) (.wait (.parity ((i+1)%2 == 0))) z⟩)) :
    ∃ a x, H.X.ev a = .own t (t,pos t (sendAt D t p i k)) 0
      (.acc ⟨sharedBytes (block u) p 8,.rmw (.strong (.relaxed,.release) sc)
        (.mb 1 0) (some .ret) x⟩) ∧ H.X.BasePath a q := by
  obtain ⟨a,x,ev,heard⟩ := Tensor.voted path ticket kind atSend ask
  have strong : H.X.MorallyStrong a q := by
    rcases near with rfl | home
    · exact Compute.post_strength ticket.active hu ticket.toSeat.owner.symm ev poll
    refine MorallyStrong.of_cta ev poll ?_ rfl rfl
    rw [Life.cta ticket.active ev,Life.cta hu poll,home]
  obtain ⟨obs,sync⟩ := heard strong
  exact ⟨a,x,ev,Obs.path H.ok obs (sync
    (by simp [rel,acc?,ev,Op.mapR,Op.rel])
    (by simp [acq,acc?,poll,Op.mapR,Op.acq]))⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.received
