import Kernels.DeepSeekRouter.Cluster.Reduce
import Kernels.DeepSeekRouter.Cluster.Quotient

/-! # The second arrival and the input to the warp scan

The cluster wait for this arrival is deferred until after the offset
barrier. In the interval, neither the scan nor the offset calculation
writes the histogram. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

def scanStart (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat) : Regs :=
  [(782,full),(781,0),(780,1),(779,tid t%32)] ++ scanIn t k d h

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem prepareScan (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow) (d : Contribution) (h : Nat → Nat)
    (p : Segment T i i 1000 4 2 (totals t A.ℓ d h) []) :
    ∃ u, Segment T i (i+14) 1017 5 3 (scanStart t A.ℓ d h)
      [(i,arrive (S := S) t 4 1000 1 u)] := by
  have hw := text H ht
  obtain ⟨u,p⟩ := p.arriveAt hw rfl rfl rfl (ad.release _ _ _)
  have p := p.alu (ns := [1,255]) (w := 1) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1,0]) (w := 0) hw rfl rfl rfl rfl rfl rfl
  have p := p.next hw rfl rfl rfl
  have p := p.alu (ns := [0xffffffff]) (w := 0xffffffff) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0xffffffff,field A.ℓ 104 4]) (w := 0xffffffff * tile A.ℓ % 2^32)
    hw rfl rfl rfl rfl rfl (shift H.contract)
  have p := p.alu (ns := [0xffffffff * tile A.ℓ % 2^32]) (w := tile A.ℓ - 1)
    hw rfl rfl rfl rfl rfl (mask H.contract)
  let sum := (partialSum h 8 + (tile A.ℓ - 1)) % 2^32
  have p := p.alu (ns := [partialSum h 8,tile A.ℓ - 1]) (w := sum) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [sum,field A.ℓ 104 4]) (w := rounded A.ℓ (partialSum h 8))
    hw rfl rfl rfl rfl rfl (signed_shift H.contract)
  have p := p.jump hw rfl rfl rfl
  have p := p.alu (ns := [tid t%32]) (w := tid t%32) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1]) (w := 1) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [full]) (w := full) hw rfl rfl rfl rfl rfl rfl
  refine ⟨u,p.keep _ ?_⟩
  by_cases act : slot t < 8*rows A.ℓ <;>
    simp only [scanStart,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
    repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster
