import Kernels.FA4SplitContext.InputMapsStore
import Kernels.FA4SplitContext.InputMapsRead
import Kernels.FA4SplitContext.InputMapsPublish

/-! # Safety of the forward descriptor workspace
An editor's exchanges are themselves writes. The other kind of
descriptor read is reached by all writes to the selected slot. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H) (all : ∀ t, H.Present t)
  {w d : H.E} {l : Location} {t u : S.Thread} {j : Nat}
include F D G R U C K all

private theorem at_maps (ht : t.1.val=1) (other : H.X.thOf d=some t)
    (mem : H.X.IsMemOp d) (atD : H.X.In d l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    H.X.Writes d ∨ Maps.Published H d l := by
  rcases mem with rd|wr
  · rcases Maps.read F D G R U C K all ht other rd atD hj loc with
      wr|⟨hw,_,_,_,iss,ev⟩
    · exact .inl wr
    exact .inr (Maps.published F D G R ht hw iss ev atD)
  exact .inl wr

theorem maps_order (ht : t.1.val=1) (hu : u.1.val=1)
    (who : H.X.thOf w=some t) (other : H.X.thOf d=some u)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d)
    (hit : H.X.In w l) (atD : H.X.In d l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  rcases at_maps F D G R U C K all hu other mem atD hj loc with wd|pub
  · rcases (Maps.store F D G R ht who wr hit hj loc).peers d wd (Maps.not_init other) atD with
      same|ordered
    · exact .inl same
    exact .inr (.inr ordered)
  exact .inr (.inr (.inl (pub.ordered w wr (Maps.not_init who) hit)))

theorem maps_feed (ht : t.1.val=1) (other : H.X.thOf d=some t)
    (rd : H.X.Reads d) (atD : H.X.In d l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w l ∧ w≠d ∧ H.X.Cause w d := by
  rcases at_maps F D G R U C K all ht other (.inl rd) atD hj loc with wd|pub
  · exact (Maps.store F D G R ht other wd atD hj loc).prior rd
  exact pub.prior

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.maps_order
#print axioms Lachesis.FA4SplitContext.Tile.Input.maps_feed
