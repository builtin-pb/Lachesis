import Kernels.FA4SplitContext.CorrOverlay
import Kernels.FA4SplitContext.CorrWriterGraph
import Kernels.FA4SplitContext.CorrRecorded
import Kernels.FA4SplitContext.CorrSharedLatest

/-! # Reducing shared publication to the earlier asynchronous fills -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {q u g d i v : Nat}

theorem Certified.protects (R : Certified H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hu : u<2) (hg : g<16) (hd : d<2) (hi : i<4)
    (ev : H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t u g d i,.write .weak v⟩)) :
    Protects H t u w := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨B,owner⟩ := R.busy ht hw ev
  have active := R.active ht hw B owner
  unfold Block.itinerary at active
  obtain ⟨_,P,ok⟩ := active
  let l := Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none))
    (pad u (t.2.2.val%128) (2*g+d)+i*4)
  have mem : (some 1,l) ∈ atCell t u g d i :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
  have touch : H.X.In w (some 1,l) := by rw [In,W15.shared_fp ev]; exact mem
  obtain ⟨_,hs',_,hg',_,hd',_,hi',j,x,get,pc,_,pos,loc,_⟩ := cell_place hw ok hn ev touch
  obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := cell_unique hw hw hu hg hd hi hs' hg' hd' hi' mem loc
  exact protect pos hu hg hd get pc ev

def PriorFills (H : History c S p f a) :=
  ∀ ⦃t : S.Thread⦄ ⦃u g d i q v w e h b⦄, t.1.val=1 → t.2.2.val/128=2 →
    u<2 → g<16 → d<2 → i<4 →
    H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t u g d i,.write .weak v⟩) →
    H.X.ev e = .unit h b → H.X.Writes e → H.X.Overlap e w →
    Protects H t u w → H.X.Cause e w

theorem Certified.shared_order (R : Certified H) (F : Frame H)
    (barrier : PriorFills H) : SharedOrder H := by
  apply R.ordered (Transpose.recordings F R)
  intro t s g d i q w v ht warp hs hg hd hi ev e wr ni ov
  obtain ⟨l,hit,atW⟩ := id ov
  rw [In,W15.shared_fp ev] at atW
  obtain ⟨j,hj,rfl⟩ := W15.shared_byte atW
  rcases output_owner F (by unfold Output.used pad; omega) wr ni hit with
    ⟨a,o,k,ls,y,ha,_,role,record⟩|⟨_,h,b,fill⟩
  · have grp : a.2.2.val/128=2 := by unfold pad at role; omega
    exact .inr ⟨a,ha,grp,o,k,ls,y,record⟩
  exact .inl (barrier ht warp hs hg hd hi ev fill wr ov
    (R.protects ht warp hs hg hd hi ev))

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.shared_order
