import Kernels.DeepSeekRouter.Cluster.Round
import Kernels.DeepSeekRouter.Cluster.Packed

/-! # Publication of offsets and the second cluster wait -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i m : Nat} {d : Contribution}

def readyOffsets (t : S.Thread) (i m : Nat) (u v : Told) : Events :=
  [(i+1,Dispatch.barrier (S := S) t m 1559 u),(i+2,wait (S := S) t (m+1) 1560 1 v)]

def routeRegs (t : S.Thread) (k : KLaunch) (d : Contribution) : Regs :=
  (1138,Arr.tokenAt.addr k)::d.retained t k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem beforeRoute (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow) (p : Segment T i i 1558 m 3 (d.retained t A.ℓ) []) :
    ∃ u v, Segment T i (i+5) 1886 (m+2) 4 (routeRegs t A.ℓ d) (readyOffsets t i m u v) := by
  have hw := text H ht
  have p := p.alu (ns := [Arr.tokenAt.addr A.ℓ]) (w := Arr.tokenAt.addr A.ℓ)
    hw rfl rfl rfl rfl rfl rfl
  obtain ⟨u,p⟩ := p.barSync hw rfl rfl (ad.gate _ _)
  obtain ⟨v,p⟩ := p.waitAt hw rfl rfl rfl (ad.acquire _ _ _)
  have p := p.alu (ns := [Arr.placeOf.addr A.ℓ,0]) (w := 1) hw rfl rfl rfl rfl rfl
    (nonzero64 (H.contract.arrays .placeOf).1 (address_lt _ _))
  have p := p.branch hw rfl rfl rfl
  refine ⟨u,v,p.keep _ ?_⟩
  simp only [routeRegs,Contribution.retained]
  split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
