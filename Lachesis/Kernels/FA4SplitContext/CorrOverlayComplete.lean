import Kernels.FA4SplitContext.CorrLowObject
import Kernels.FA4SplitContext.CorrOverlayHandoff

/-! # The epilogue wait has exactly one possible source -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Exec Tile Tile.Low Classical
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {e z : H.E} {x u : Nat}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
include F D G R

private theorem source (hu : u<2) (arr : Sender H x (160+8*u) e) :
    Signal H x u e := by
  obtain ⟨rd,wr,fp⟩ := arr.reading
  have hit : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (160+8*u)) := by
    rw [In,fp]
    exact List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨t,i,k,ls,v,ht,same,warp,issue,ev⟩ :=
    (read_kind F D G R (j:=160+8*u) (by omega) rd hit).2 wr (by omega) (by omega)
  refine ⟨_,_,_,v,ht,same,warp,issue,?_⟩
  rcases arr with ⟨_,_,_,_,_,_,_,_,st⟩ | ⟨_,_,_,_,_,_,_,_,_,_,sig,_⟩
  · cases ev.symm.trans st.event
  cases ev.symm.trans sig
  exact ev

theorem occupied (live : x<c.tickets c.batch) (hu : u<2)
    (wait : ∃ r, H.X.fp r = shared x (160+8*u) 8 ∧ H.X.Reads r ∧ H.X.obj r) :
    ∃ A i, FinalWord H x u A i := by
  obtain ⟨r,fp,rd,ob⟩ := wait
  have ok : Low.slot (160+8*u) := by unfold Low.slot; omega
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (160+8*u)) ∈
      shared x (160+8*u) 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,i,fresh,_⟩ := Low.read F (barriers F) ok rd (.inl ob) mem (by rwa [In,fp])
  have origin := fun e (he : e ∈ traffic H x (160+8*u)) =>
    source F D G R hu (traffic_iff.mp he)
  refine ⟨_,_,final_word F D G R live hu ⟨?_,?_⟩ fresh.fp origin⟩
  · have capacity : (Low.site (160+8*u)).2=⟨1,by decide⟩ := by
      rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> rfl
    rw [← capacity]
    exact object F D G R ok fresh
  intro e he
  obtain ⟨rd,wr,eq⟩ := (traffic_iff.mp he).reading
  obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := origin _ he
  exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,eq,fresh.fp],
    by rw [wv,rv,acc?,ev]; rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.occupied
