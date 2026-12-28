import Kernels.FA4SplitContext.InputRegisterEvent
import Kernels.FA4SplitContext.InputRegisterFull
import Kernels.FA4SplitContext.StreamCompleted

/-! # Register rounds for all sixteen warps -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

theorem registerLanes (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H)
    (U : H.Units) (all : ∀ t,H.Present t) :
    ∀ t : S.Thread, t.1.val=1 → W15.RegisterLane H t (Reg.site (t.2.2.val/128)) := by
  intro t ht
  by_cases last : t.2.2.val/32 = 15
  · rw [show t.2.2.val/128=3 by omega]
    exact W15.register_lane F D G ht last (all t)
  refine ⟨fun {_ _ _} => Reg.locate F ht,fun {_ _} => Reg.single H ht,?_⟩
  intro done
  have exit := History.forward_exits U all (History.supplied F D R K) done t ht
  have lim := (limits H ht).2
  obtain ⟨pc,e,i,k,v,ev⟩ := Reg.reached F D G R C K ht (all t) exit (by omega)
  have hit : H.X.In e (some 1,.wg t.2.1.val (t.2.2.val/128)) := by
    rw [In,fp_own ev]
    exact .head _
  exact ⟨e,(Reg.locate F ht (by simp [thOf,ev])
    (.inr (by rw [Writes,acc?,ev]; rfl)) hit).2.2⟩

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.registerLanes
