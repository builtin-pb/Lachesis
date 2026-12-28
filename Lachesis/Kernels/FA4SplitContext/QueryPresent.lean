import Kernels.FA4SplitContext.QueryPresentIssue
import Kernels.FA4SplitContext.InputCovered

/-! # Every query byte seen by the matrix warp already has a writer -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Prepare Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k n d : Nat}
  {e w q z : H.E} {v : Val}
open Partial (low high)

theorem query_present (R : Runner H B t) (M : Reader H B u) (U : H.Units)
    (hs : s<2) (_hj : j<Soft.size B) (hk : k<12)
    (pt : Combine.Point M.path i (Matrix.Leader.base c p u B.b+Matrix.Index.q s j k))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma (64*s) (128,64) false)))
    (unit : H.X.ev q=.unit z ⟨Matrix.qBytes u.2.1.val s k,.read .weak (.feed .src) v⟩)
    {l : Dispatch.Location} (touch : H.X.In q l) :
    ∃ d<3, ∃ w, R.StripWrite (Loader.Index.query s+(5+2*d)) w ∧ H.X.Writes w ∧
      H.X.In w l ∧ ¬H.X.IsInit w := by
  obtain ⟨o,rfl,lo,hi⟩ := (Matrix.query_fetch ev hk unit).inside l touch
  obtain ⟨q',n,v',wait⟩ := QueryReceipt.acquired M hs pt ev
  let d := (o-Matrix.queries s)/16384
  have hd : d<3 := by unfold d;omega
  have same := M.owner.symm.trans R.owner
  rw [same] at wait
  obtain ⟨i,z,at_,issue⟩ := QueryReceipt.issue R U hs hd wait
  obtain ⟨_,get⟩ := Loader.Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (low c B.b B.s) (high c B.b B.s) B.b hs hd
  refine ⟨d,hd,?_⟩
  rw [same]
  exact (R.straight_target get).covers U at_ issue
    (by unfold Loader.query d Matrix.queries at *;omega)
    (by change o<Loader.query s d+16384;unfold Loader.query d Matrix.queries at *;omega)

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.query_present
