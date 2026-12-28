import Kernels.FA4Backward.Main.LoadReadEvidence
import Kernels.FA4Backward.Main.ComputeValueCensus
import Kernels.FA4Backward.Main.LifeMatrix

/-! # Only a grant or a paired instruction can be remote -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {c r d n : Nat} {pos : S.Thread → Nat → Nat} {op : AsyncOp}

theorem Data.lifetime
    (path : Load.Evidence D H pos)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hc : S.prog.Complete H.runs)
    (a : Data D H pos c r d e t n op)
    (remote : H.X.Remote e (some 1,.cell c r d)) :
    H.X.InLifetime (1,c) e := by
  obtain ⟨o,issue,effect⟩ := a.work
  have no : block t ≠ c := by
    intro eq
    have origin := Life.origin a.active (e:=e) ⟨o,0,_,issue,.inr effect⟩
    exact remote.2.2.2 (by rw [Life.home_cell,origin,eq])
  have h := a.active
  have plain := a.payload.1.1
  cases a.label with
  | multiply hw even el _ _ owner _ _ =>
    obtain ⟨j,hj,eq⟩ := owner
    rw [← eq]
    exact Life.matrix (fun _ ht => path.emb ht) rounds path.runs hc path.proto h hw even el
      hj issue rfl ⟨plain,effect⟩
  | read | store | query | final => contradiction

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Data.lifetime
