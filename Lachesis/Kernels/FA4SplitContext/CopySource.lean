import Kernels.FA4SplitContext.CopyPrivate

/-! # The numerical word read by each copy, indexed by strip coordinates -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}
open Dispatch (Location)
variable {i : Nat × Nat × Nat} {z d w : H.E} {v : Val} {l : Location}
variable (R : Region c x n col row h off)
  (F : Frame H) (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (ev : H.X.ev z = .unit d ⟨sources c p.ℓ x n col row h,.read .weak (.feed .src) v⟩)
include R F A ev

theorem Region.given (rf : H.X.rf w l z) :
    ∃ N, H.X.wv w = .num N ∧ H.X.IsInit w := by
  obtain ⟨wr,rd,hw,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,R.fetched ev] at hl
  obtain ⟨⟨r,e,y⟩,ha,rfl⟩ := List.mem_map.mp hl
  have init := R.clean F A ha wr hw
  obtain ⟨hi,hr⟩ := List.mem_filter.mp ha
  obtain ⟨_,he,hy⟩ := mem.mp hi
  refine ⟨input c f.ℓ x (row+r) h (col+e)/256^y%256,?_,init⟩
  obtain ⟨l',v',hw'⟩ := init
  rw [In,fp,hw',List.mem_singleton] at hw
  subst l'
  rw [wv,hw',H.graph.initial_value hw']
  exact R.initial H (r:=r) (e:=e) (y:=y) (of_decide_eq_true hr) he hy

theorem Region.read :
    ∃ N, H.X.rv z = .num N ∧ ∀ j r e y, (active x n row)[j]?=some (r,e,y) →
      N/256^j%256 = input c f.ℓ x (row+r) h (col+e)/256^y%256 := by
  have rd : H.X.Reads z := by rw [Reads,acc?,ev]; rfl
  rcases H.ok.wf.rv_wf z rd with ⟨ho,w,l,rf,hv⟩|⟨⟨N,hN,_⟩,valid⟩
  · obtain ⟨_,hw,_⟩ := R.given F A ev rf
    simp [hv,hw,Val.obj] at ho
  refine ⟨N,hN,?_⟩
  intro j r e y get
  let l : Location := (none,(fromByte c p.ℓ x col row h (r,e,y)).2)
  have at_ : (H.X.fp z)[j]?=some l := by rw [R.fetched ev,List.getElem?_map,get]; rfl
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total _ _ rd (List.mem_of_getElem? at_)
  obtain ⟨_,_,hw,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have ha := List.mem_of_getElem? get
  obtain ⟨l',v',hw'⟩ := R.clean F A ha (H.ok.wf.rf_wf _ _ _ rf).1 hw
  rw [In,fp,hw',List.mem_singleton] at hw
  subst l'
  obtain ⟨hi,hr⟩ := List.mem_filter.mp ha
  obtain ⟨_,he,hy⟩ := mem.mp hi
  have space : (H.X.space l).bits=8 := by rw [H.graph.space];rfl
  have value : H.X.wv w = .num (input c f.ℓ x (row+r) h (col+e)/256^y%256) := by
    rw [wv,hw',H.graph.initial_value hw']
    exact R.initial H (of_decide_eq_true hr) he hy
  have out := (valid w l rf).2 j 0 (input c f.ℓ x (row+r) h (col+e)/256^y%256)
    at_ (by rw [fp,hw'];rfl) (by rw [space,value,part_eight]; simp)
  rwa [space,hN,part_eight,Option.some.injEq] at out

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.Region.read
