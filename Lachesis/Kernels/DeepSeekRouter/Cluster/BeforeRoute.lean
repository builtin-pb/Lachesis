import Kernels.DeepSeekRouter.Cluster.Round
import Kernels.DeepSeekRouter.Cluster.Packed

/-! # Publication of offsets and the second cluster wait -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i m : Nat} {d : Contribution}

def readyOffsets (t : S.Thread) (i m : Nat) (u v : Told) : Events :=
  [(i+4,Dispatch.barrier (S := S) t m 1585 u),(i+5,wait (S := S) t (m+1) 1586 1 v)]

def routeRegs (t : S.Thread) (k : KLaunch) (d : Contribution) : Regs :=
  (1164,Arr.tokenAt.addr k)::(1163,slot t)::d.retained t k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem beforeRoute (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow) (p : Segment T i i 1581 m 3 ((1148,rank t)::d.retained t A.ℓ) []) :
    ∃ u v, Segment T i (i+8) 1912 (m+2) 4 (routeRegs t A.ℓ d) (readyOffsets t i m u v) := by
  have hw := text H ht
  have hx := limits H ht
  have p := p.alu (ns := [rank t,8]) (w := 256*rank t) hw rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 256) rfl]; omega)
  have p := p.alu (ns := [tid t]) (w := tid t) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256*rank t,tid t]) (w := slot t) hw rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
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
