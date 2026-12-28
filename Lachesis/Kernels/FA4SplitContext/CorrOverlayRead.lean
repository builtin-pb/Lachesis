import Kernels.FA4SplitContext.CorrOverlayWord

/-! # The shared proxy fence orders the asynchronous reads of Q -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile Exec Classical
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u g d i q v x stage m : Nat}
  {t s : S.Thread} {w e j : H.E} {l : Location}

private theorem query_home (h : l ∈ Matrix.qBytes x stage m) :
    H.X.space l = .shared ∧ H.X.home l = (1,x) := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [home]
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem before_read {A : Finset H.E} {y : H.E} (last : FinalWord H t.2.1.val u A y)
    {k : Nat} {z : Val}
    (ht : t.1.val=1) (hs : s.1.val=1) (same : s.2.1.val=t.2.1.val)
    (issued : H.X.ev j = .own s (s,k) 0 (.issue (.mma (64*stage) (128,64) false)))
    (unit : H.X.ev e = .unit j ⟨Matrix.qBytes t.2.1.val stage m,.read .weak (.feed .src) z⟩)
    (early : ∀ h, Posted H t.2.1.val u h → H.X.po j h)
    (store : H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t u g d i,.write .weak v⟩))
    (protect : Protects H t u w) : H.X.Cause e w := by
  obtain ⟨r,b,_,_,_,wait,fence,rb,bw,_⟩ := protect
  obtain ⟨sameFp,_,ea,h,_,post,signal⟩ := last.witness wait
  obtain ⟨_,_,_,_,_,_,_,_,_,commit,_⟩ := post.order (by decide : 0 < 2)
  have job : H.X.asyncOp j = some (.mma (64*stage) (128,64) false) := by rw [asyncOp,issued]
  have launch : H.X.Issued e j (.mma (64*stage) (128,64) false) :=
    ⟨by rw [issueOf,unit],job⟩
  have async := proxy_async unit rfl job rfl (fun _ h => by
    rw [(query_home (H:=H) h).1]; decide) (by simp [Op.operand?])
  have cta := W15.on_cta fence ht rfl
  have done : H.X.ctaOf e = H.X.ctaOf b := by
    rw [cta]
    simp only [ctaOf,thOf,unit,issued,H.cta_location,hs,same]
    cases hf : (Matrix.qBytes t.2.1.val stage m).find? (H.X.space · = .shared) with
    | none => rfl
    | some loc => exact (query_home (H:=H) (List.mem_of_find?_eq_some hf)).2
  have fp : H.X.fp e = Matrix.qBytes t.2.1.val stage m := by
    rw [fp_unit unit]
    simp only [Matrix.qBytes,Matrix.operand,List.map_flatMap,List.map_map]
    rfl
  exact q_read_overwrite H.ok last.1 last.2.2.1 launch (by rw [obj,acc?,unit]; rfl)
    rfl (early h post) (by rw [asyncOp,commit]) signal ea wait sameFp rb fence async done
    (fun l hit => by
      rw [In,fp] at hit
      rw [cta]
      exact query_home (H:=H) hit)
    bw (by rw [tcgen05,store]) (by rw [proxy,store])
    (by rw [Exec.address,Exec.address,unit,store]; rfl)

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.before_read
