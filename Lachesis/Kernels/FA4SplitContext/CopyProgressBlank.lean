import Kernels.FA4SplitContext.CopyProgressQPoint
import Kernels.FA4SplitContext.OverlayDrain

/-! # Neither the primary Q count nor its rearm can be present before entry
There are no primary contributions under this ceiling. A lone rearm
would have to observe the completion of the absent primary phase. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec Classical
open Dispatch (Location)
open Corr.Fix (Block)
open Corr.Fix.Overlay Corr.Fix.Overlay.Query
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t v : S.Thread} {B : Block c} {R : Runner H B t}
  {o k u : Nat} {e w : H.E}

def Seen (H : History c S p f a) (x o : Nat) :=
  ∃ e, H.X.fp e=shared x o 8 ∧ H.X.Reads e ∧ H.X.obj e

theorem fresh (R : Runner H B t) (slot : Low.slot o)
    (cap : (Low.site o).2=⟨1,by decide⟩) (used : Seen H t.2.1.val o) :
    ∃ z, H.X.MbObj (traffic H t.2.1.val o) z ⟨1,by decide⟩ ∧
      H.X.fp z=shared t.2.1.val o 8 := by
  obtain ⟨r,fp,rd,ob⟩ := used
  have mem : Corr.Fix.Output.atByte t.2.1.val o ∈ shared t.2.1.val o 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,z,init,_⟩ := Low.read R.lane.frame (barriers R.lane.frame) slot rd (.inl ob)
    mem (by rwa [In,fp])
  refine ⟨z,?_,init.fp⟩
  rw [←cap]
  exact object R.lane.frame R.lane.inputs R.lane.setup R.lane.receipts slot init

theorem q_blank (U : H.Units) (hu : u<2) (bound : Ceiling R (base B+ask u))
    (used : Seen H t.2.1.val (8*u)) :
    ∃ z, H.X.MbWord ∅ z ⟨1,by decide⟩ ∧ H.X.fp z=shared t.2.1.val (8*u) 8 := by
  obtain ⟨z,obj,fp⟩ := fresh R (by unfold Low.slot;omega)
    (by interval_cases u <;> rfl) used
  obtain ⟨i,j,sites⟩ := Corr.Fix.Overlay.Query.positions c p f t B.b
  have late := fun a ha => only_late U hu bound sites (e:=a) ha
  by_cases none : traffic H t.2.1.val (8*u)=∅
  · rw [none] at obj
    exact ⟨z,⟨obj,by simp⟩,fp⟩
  obtain ⟨e,mem⟩ := Finset.nonempty_iff_ne_empty.mpr none
  obtain ⟨charge,d,n,v,ev,po⟩ := late e mem
  have single : traffic H t.2.1.val (8*u)=insert e ∅ := by
    ext l
    simp only [Finset.mem_insert,Finset.notMem_empty,or_false]
    exact ⟨fun h => (late _ h).1.unique charge,fun eq => eq.symm ▸ mem⟩
  have rd := (traffic_iff.mp mem).reading
  rw [single] at obj
  obtain ⟨ok,last,_⟩ := q_rules (A:=(∅:Finset H.E)) (da:=Query.count H)
    (dt:=delta H) (by simp) (by simp) (by simp)
  have same : H.X.SameFp d z := fun _ => by rw [In,In,W15.shared_fp ev,fp]
  have paid := (before_rearm H.ok obj (fun a ha => by
    have ha' : a=e := by simpa using ha
    subst a
    exact ⟨rd.1,rd.2.1,rd.1.not_init,fun _ => by rw [In,In,rd.2.2,fp],charge.1⟩)
    ok last ev same po).1
  simp at paid

theorem no_wait (U : H.Units) (hu : u<2) (bound : Ceiling R (base B+ask u)) {raw}
    (ev : H.X.ev e=.own v (v,k) 1 (.acc ⟨shared t.2.1.val (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) raw⟩)) : False := by
  obtain ⟨z,word,fp⟩ := q_blank U hu bound ⟨e,W15.shared_fp ev,
    by rw [Exec.Reads,acc?,ev];rfl,by rw [obj,acc?,ev];rfl⟩
  have paid := (commit_phase H.ok word (by simp) ev
    (fun _ => by rw [In,In,W15.shared_fp ev,fp])).1
  simp at paid

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.no_wait
