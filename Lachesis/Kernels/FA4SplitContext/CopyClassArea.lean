import Kernels.FA4SplitContext.CopyClassSpan

/-! # Locations and uniqueness for each of the three strip families -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite
open Front Flow Prepare Exec
open Corr.Fix (Block)
open Partial (high low)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {e : H.E} {u j d : Nat}

theorem query_area (_U : H.Units) (hu : u<2) (hd : d<3)
    (a : R.StripWrite (Index.query u+(5+2*d)) e) :
    R.Area (Index.query u+(5+2*d)) (Loader.query u d) 16384 e := by
  obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (low c B.b B.s) (high c B.b B.s) B.b hu hd
  exact (R.straight_target get).area (query_box c _ B.hh hu hd) a

theorem key_area (_U : H.Units) (hj : j<Soft.size B) (hd : d<3)
    (a : R.StripWrite (Index.key j+(5+2*d)) e) :
    R.Area (Index.key j+(5+2*d)) (slice (2*j) d) 8192 e := by
  obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (rounds hj) hd R.ordinary
  exact (R.straight_target get).area (key_box c _ _ B.hh hd) a

theorem value_area (U : H.Units) (hj : j<Soft.size B) (hd : d<2)
    (a : R.StripWrite (Index.value j+(5+2*d)) e) :
    R.Area (Index.value j+(5+2*d)) (slice (2*j+1) d) 8192 e := by
  obtain ⟨_,lo,hi,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    R.ordinary (rounds hj) hd
  exact (R.mapped_target U lo hi get).area (value_box H.contract _ _ B.hb B.hh hd) a

end Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite.query_area
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite.key_area
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite.value_area
