import Kernels.FA4SplitContext.KVSupply
import Kernels.FA4SplitContext.StreamProducts
import Kernels.FA4SplitContext.MatrixElements

/-! # All three shared inputs of a completed product group -/
namespace Lachesis.FA4SplitContext
open Front Flow Tile Tile.Matrix Corr.Fix
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

set_option maxHeartbeats 430000 in
theorem History.forward_inputs (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (C : Certified H) (all : ∀ t, H.Present t)
    (exit : ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e=.own t q k .exit) : ForwardInputs H := by
  intro B t i g L owner tile valid issued
  have hu : i/128%2<2 := by omega
  obtain ⟨l,_,⟨R⟩⟩ := Loader.runner F D G A L.lane.1 owner
  have ex := exit l R.lane.editor.1
  obtain ⟨M,_,point⟩ := L.reader F D G A owner (all t)
  refine Strips.row F A issued ?_ tile valid
  constructor
  · intro j hj d hd
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu (L.fits hj) hd
    exact KV.query_data R M U C ex hu hj hd (point get) (issued.q j hj d hd)
  · intro j hj d hd
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu (L.fits hj) hd
    exact KV.key_data R M U C ex hu hj hd (point get) (issued.q j hj d hd)
  intro j hj d hd n hn
  obtain ⟨_,get⟩ := Index.v_at (S.prog.env t) t.2.1.val hu (L.fits hj) hd
  let index := L.pos (Index.v (iterations c t.2.1.val B.b) (i/128%2) j d)
  have pt : Combine.Point M.path index (Leader.base c p t B.b+Index.v (Soft.size B-1) (i/128%2) j d) := by
    exact (congrArg (fun n => Combine.Point M.path index
      (Leader.base c p t B.b+Index.v n (i/128%2) j d)) M.turns).mp (point get)
  exact KV.value_data R M U C ex hu hj hd pt (issued.v j hj d hd) hn

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.forward_inputs
