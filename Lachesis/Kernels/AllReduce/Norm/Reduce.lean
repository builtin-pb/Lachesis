import Kernels.AllReduce.Norm.Subtotals
import Kernels.AllReduce.Norm.Plan

/-! # The two passes use disjoint registers -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def combine (U V : Nat → Nat) (k : Nat) : Nat :=
  if k=278 ∨ 301 ≤ k then V k else U k

variable {S : Launches} {C : Calls} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1)}
  {i n x u a d s q z : Nat} {P : Nat → Nat}

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

theorem reduce (H : History S C) (hn : 8 ≤ t.1.val%16) (lane : t.2.2.val=u)
    (p : T.Walk i i Site.weight 1 ((95,P 95)::across n x u a d s q z P) []) :
    ∃ (W : Nat → Nat), ∃ f g c, ∃ v : VectorRead, W 95 = P 95 ∧ WarpAdds W 95 280 294 ∧
      WarpAdds W 301 305 278 ∧ Inputs u 280 W f ∧ Inputs u 305 W g ∧
      W 301 = (if u%32 < 28 then v.get 0 else 0) ∧
      T.Walk i (afterWarp u i) 306 12 ((278,W 278)::across n x u a d s q z P)
        (warp (S := S) t i W f g c v) := by
  subst u
  have start := to_pass (H.norm_text t hn) p
  obtain ⟨U,f,hU,dU,inU,p1⟩ := run_pass (second := false) H hn rfl start.resume
  have put := share H hn rfl p1.resume
  obtain ⟨c,bar⟩ := partials_bar H hn put.resume
  obtain ⟨v,get⟩ := gather H hn rfl bar.resume
  obtain ⟨V,g,hV,dV,inV,p2⟩ := run_pass (second := true) H hn rfl get.resume
  have path := ((((start.join p1).join put).join bar).join get).join p2
  exact ⟨combine U V,f,g,c,v,hU,
    ⟨dU.add16,dU.add8,dU.add4,dU.add2,dU.add1⟩,
    ⟨dV.add16,dV.add8,dV.add4,dV.add2,dV.add1⟩,
    ⟨inU.at16,inU.at8,inU.at4,inU.at2,inU.at1⟩,
    ⟨inV.at16,inV.at8,inV.at4,inV.at2,inV.at1⟩,hV,path⟩

end Lachesis.AllReduce.Norm
