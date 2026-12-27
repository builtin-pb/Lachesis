import Kernels.DeepSeekRouter.Producer.Cuts

/-! # Building and sorting the four keys carried by a lane -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j : Nat} {rs : Acts} {d : Groups t}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
theorem network (H : History g S a b) (ht : t.1.val = 0)
    (z : Gather d) (p : W T g i j 294 15 (memberD t d z.u z.v z.w z.x) rs) :
    W T g i (j+60) 354 15 (loopRegs t 0 0 z.pad z.sorted)
      (rs ++ [(j,param (S:=S) g t 200 4 8)]) := by
  have p := p.get H ht 200 rfl site_ok rfl (by decide) (by decide) (by decide) (by decide)
    H.contract.selectArgs.divide.1
  producer_alu p 9
  have p := p.pin (w:=z.u.key t) rfl
  producer_alu p 9
  have p := p.pin (w:=z.v.key t) rfl
  producer_alu p 9
  have p := p.pin (w:=z.w.key t) rfl
  producer_alu p 9
  have p := p.pin (w:=z.x.key t) rfl
  producer_alu p 11
  have p := p.branch rfl site_ok rfl
  producer_alu p 5
  have p := p.branch rfl site_ok rfl
  producer_alu p 5
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.Router.Producer
