import Kernels.FA4SplitContext.CopyPosted

/-! # The transfers belonging to one scheduled block -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}
open Partial (low high)
namespace Runner
variable (R : Runner H B t) (U : H.Units) (ex : ∃ q k e, H.X.ev e=.own t q k .exit)

private theorem count (hj : j<Soft.size B) : j ≤ high c B.b B.s - 1 - low c B.b B.s := by
  unfold Soft.size at hj
  omega

private theorem small (R : Runner H B t) : B.b≠4294967295 := by
  have := R.lane.host
  have := H.contract.batch_le
  omega

include R U ex
theorem query_post (hu : u<2) (hd : d<3) :
    ∃ z, R.Posting (Index.query u+(5+2*d)) z .q c.queries (64*d)
      (c.q B.b+B.m*256+128*u) B.h (query u d) (8*u) := by
  obtain ⟨_,hit⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (low c B.b B.s) (high c B.b B.s) B.b hu hd
  exact R.straight U ex hit

theorem key_post (hj : j<Soft.size B) (hd : d<3) :
    ∃ z, R.Posting (Index.key j+(5+2*d)) z .k c.keys (64*d)
      (c.k B.b+Partial.start (high c B.b B.s) j) B.h (slice (2*j) d) (fullOff (2*j)) := by
  obtain ⟨_,hit⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (count hj) hd R.small
  exact R.straight U ex hit

theorem value_post (hj : j<Soft.size B) (hd : d<2) :
    ∃ z, R.Posting (Index.value j+(5+2*d)) z .v (c.k (B.b+1)) (64*d)
      (c.k B.b+Partial.start (high c B.b B.s) j) B.h (slice (2*j+1) d)
      (fullOff (2*j+1)) := by
  obtain ⟨_,lo,hi,hit⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    R.small (count hj) hd
  exact R.through_map U ex lo hi hit

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.value_post
