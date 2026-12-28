import Kernels.FA4SplitContext.InputMapsPoint
import Kernels.FA4SplitContext.InputMapsActive

/-! # The slot's release and subsequent acquire carry every write
Each seed has the same allocation address as the whole map. Relate it
directly to the proxy fences, as for each full-width replacement. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Exec Loader
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {d e w : H.E}
  {v : Val} {i j k q : Nat} {l : Location}

structure Published (H : History c S p f a) (d : H.E) (l : Location) : Prop where
  prior : Fed H d l
  ordered : ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.Cause w d

private theorem all_before (M : Runner H B t) (band : Bands c p f t B.b j k)
    (iss : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb))
    (rd : H.X.ev d=.unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
      .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) v⟩)
    (pt : Combine.Point M.path i q) (acq : Acquired c p f t B.b k q)
    (mem : l ∈ slot c p.ℓ t.2.1.val 0 128)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) : H.X.Cause w d := by
  obtain ⟨g,lt,earlier,acquire⟩ := acq
  obtain ⟨a,ha,pa⟩ := fence_prior pt iss earlier acquire
  obtain ⟨f,release,pf⟩ := fence_prior pt iss (lt.trans earlier) band.publish
  have pre : H.X.proxy w=.generic ∧ H.X.address w=H.X.address d ∧ H.X.BasePath w f := by
    rcases M.lane.writes M.ok band le_rfl mem wr ni hit with
      ⟨s,hs,_,pw,_,m,hm,ev⟩|⟨n,hn,_,_,_,pw,ev,_⟩
    · have gap := band.gap
      refine ⟨by rw [proxy,ev];rfl,?_,ordinary ev release
        ((pw.order pf).mpr (by unfold placeOf; split <;> omega))
        (by rw [tcgen05,ev];rfl) (by rw [tcgen05,release])⟩
      rw [address,ev,address,rd]
      exact slot_alias H M.lane.small (show 8*(4*s+m)<128 by omega) (by decide)
    exact ⟨by rw [proxy,ev];rfl,by rw [address,ev,address,rd];rfl,
      ordinary ev release ((pw.order pf).mpr (by omega))
        (by rw [tcgen05,ev];rfl) (by rw [tcgen05,release])⟩
  exact (edit_before pre.1 release ha iss rfl rd pre.2.1 ((pf.order pa).mpr lt)
    ((pa.order pt).mpr earlier) pre.2.2).2

theorem published (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (iss : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb))
    (rd : H.X.ev d=.unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
      .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) v⟩)
    (hit : H.X.In d l) : Published H d l := by
  obtain ⟨B,⟨M⟩⟩ := selected F D G R ht hw iss rd
  obtain ⟨j,k,band⟩ := bands (c:=c) (p:=p) M.lane.editor M.ordinary
  obtain ⟨q,pt,acq⟩ := acquired_at M band iss rd
  have mem : l ∈ slot c p.ℓ t.2.1.val 0 128 := by
    rw [In,fp_unit rd] at hit
    rwa [←on_slot H M.lane.small (show 0+128≤128 by decide)]
  refine ⟨?_,fun _ wr ni hw => all_before M band iss rd pt acq mem wr ni hw⟩
  obtain ⟨w,nine,prior⟩ := last_edit band pt acq iss rd
  obtain ⟨_,_,_,_,ev,_⟩ := id nine
  exact ⟨w,by rw [Writes,acc?,ev];rfl,not_init_own ev,
    by rw [In,nine.slot M.lane.small]; exact mem,prior⟩

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.published
