import Kernels.FA4Backward.Main.ForwardTail
import Kernels.FA4Backward.Main.ForwardCut
import Kernels.FA4Backward.Main.PortProtocol

/-! # Local progress reduced to current parity tests

The simple predicates used for the two ends allow an instruction
with the same shape to witness a stall. Apply the exact obstruction
result to the body, then separate body and tail records. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i : Nat}

theorem interior (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (poll : Polls σ D pos (inside D)) : Interior σ D := by
  have clear (t : S.Thread) (h : Active D t) (i : Nat) (mi : inside D t i) :
      ¬Pending σ D t i := by
    intro p
    have miss : ¬σ.Done t := by
      obtain ⟨_,_,_,wait,_⟩ := p
      exact fun done => wait.1.1 (done _ wait.2)
    obtain ⟨j,z⟩ := stopped_at h before (emb t h) miss
    exact (Forward.inner D).no_stop before emb poll h (both_inside h before mi p z.pending) z
  refine ⟨?_,?_,?_,?_⟩
  · intro t h hw j _ hi
    exact clear t h j ⟨fun _ => False.elim (by omega),fun _ => hi⟩
  · intro t h hw j _ hi
    exact clear t h j ⟨fun _ => hi,fun _ => False.elim (by omega)⟩
  all_goals intro t h hw j _ _; exact clear t h j ⟨by omega,by omega⟩

theorem resolved (before : σ.Earlier 1)
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))
    (poll : Polls σ D pos (inside D)) (h : Active D t) : σ.Done t ∧ σ.Finished t := by
  have prot := plan.protocol emb (fun _ ht => Cluster.from_embeddings emb ht) σ.sound
  exact progress (interior before emb poll) before prot emb h

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.resolved
