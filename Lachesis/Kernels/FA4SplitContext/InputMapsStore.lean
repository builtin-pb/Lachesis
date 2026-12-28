import Kernels.FA4SplitContext.InputMapsIdle
import Kernels.FA4SplitContext.InputMapsActive

/-! # All noninitial writes to map storage
The byte index selects a CTA, independently of the writing lane. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec Loader
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  {w : H.E} {l : Location} {j : Nat}
include F D G R

theorem Maps.store (ht : t.1.val=1) (who : H.X.thOf w=some t)
    (wr : H.X.Writes w) (hit : H.X.In w l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) : Maps.Store H w l := by
  obtain ⟨hx,mem⟩ := Maps.slot_mem H hj loc
  have ni := Maps.not_init who
  rcases lt_or_ge (j/128) (c.tickets c.batch) with active|gone
  · obtain ⟨u,_,_,_,_,same,_,ev,_⟩ := slot_writer F R hx le_rfl mem wr ni hit
    obtain rfl : u=t := by simpa [thOf,ev] using who
    obtain ⟨B,owner⟩ := Soft.live_block H (show u.2.1.val<c.tickets c.batch by rwa [same])
    obtain ⟨s,cta,⟨M⟩⟩ := Loader.runner F D G R ht owner
    obtain ⟨i,k,band⟩ := bands (c:=c) (p:=p) M.lane.editor M.ordinary
    rw [← same,← cta] at mem
    exact Maps.live M.lane M.ok band mem wr ni hit
  obtain ⟨no,num,alone⟩ := Maps.idle F D R hx mem gone wr ni hit
  exact ⟨num,fun rd => (no rd).elim,fun d wd nd hd => .inl (alone d wd nd hd)⟩

theorem maps_num (ht : t.1.val=1) (who : H.X.thOf w=some t)
    (wr : H.X.Writes w) (hit : H.X.In w l)
    (hj : j<c.bytes .maps) (loc : AtByte f.ℓ (c.base .maps+j) l) :
    ∃ v, H.X.wv w=.num v :=
  (Maps.store F D G R ht who wr hit hj loc).num

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.maps_num
