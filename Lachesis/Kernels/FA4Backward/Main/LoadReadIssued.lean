import Kernels.FA4Backward.Main.LoadReadSites
import Kernels.FA4Backward.Main.Roles
import Kernels.FA4Backward.Closed

/-! # Dynamic TMA and statistics records on completed main paths -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t : S.Thread} {i j : Nat}

private theorem copied {body : Record → Prop} (hw : warp t = 13)
    (done : (schedule (Main.actions D) (finish D) t).Finished t (H.runs t) (Main.actions D t))
    (mem : Act.localStep body ∈ program D t) :
    ∃ n : Nat, ∃ r, (H.runs t)[n]? = some r ∧ body r := by
  have ms : Act.localStep body ∈ Main.actions D t := by
    have eq : role D t = program D t ++ [fixed exitRecord] := by
      simp only [role,hw,show ¬13<4 by decide,show ¬13<12 by decide,
        show ¬(13:Nat)=12 by decide,↓reduceIte]
    rw [Main.actions,eq]
    exact List.mem_append_right _ (List.mem_cons.mpr (.inr (List.mem_append_left _ mem)))
  obtain ⟨_,pos,_,path⟩ := done
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp ms
  obtain ⟨r,_,hr,form,_⟩ := path.seen j _ get
  exact ⟨pos j,r,hr,form.1.1⟩

theorem emitted (hw : warp t = 13)
    (done : (schedule (Main.actions D) (finish D) t).Finished t (H.runs t) (Main.actions D t))
    (e : lane t = leader D t) (hi : i < work D t) (hj : j < 2) (f : Tile.Plane) :
    ∃ n : Nat, ∃ y, (H.runs t)[n]? = some
      (Tile.record D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier y) := by
  obtain ⟨n,r,hr,y,rfl⟩ := copied hw done (tensor_mem e hi hj f)
  exact ⟨n,y,hr⟩

theorem statistics (hw : warp t = 13)
    (done : (schedule (Main.actions D) (finish D) t).Finished t (H.runs t) (Main.actions D t))
    (e : lane t = leader D t) (hi : i < work D t) :
    (∃ n : Nat, ∃ y, (H.runs t)[n]? = some
      (record D t .dot (firstTile D t+i) 214528 48 y)) ∧
    (∃ n : Nat, ∃ y, (H.runs t)[n]? = some
      (record D t .log₂ (firstTile D t+i) 214016 32 y)) := by
  obtain ⟨dot,log⟩ := stats_mem e hi
  obtain ⟨n,_,hd,y,rfl⟩ := copied hw done dot
  obtain ⟨m,_,hl,z,rfl⟩ := copied hw done log
  exact ⟨⟨n,y,hd⟩,m,z,hl⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.emitted
#print axioms Lachesis.Backward.Main.Load.statistics
