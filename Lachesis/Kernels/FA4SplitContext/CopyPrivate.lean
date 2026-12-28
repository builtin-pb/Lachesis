import Kernels.FA4SplitContext.CopyInput
import Kernels.FA4SplitContext.MapProtectDomains

/-! # The copy engine's source allocations stay private to the caller -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}
open Dispatch (Location)
variable {i : Nat × Nat × Nat} {z w : H.E} {d : H.E} {v : Val}
variable (R : Region c x n col row h off)
  (F : Frame H) (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)

include R in
theorem Region.location (H : History c S p f a) (hi : i ∈ active x n row) :
    ∃ j < c.bytes x, AtByte f.ℓ (c.base x+j) (none,(fromByte c p.ℓ x col row h i).2) := by
  obtain ⟨hi,ok⟩ := List.mem_filter.mp hi
  obtain ⟨_,he,hy⟩ := mem.mp hi
  obtain ⟨lo,up⟩ := R.bounds (i:=i) he hy (of_decide_eq_true ok)
  refine ⟨src c x col row h i - c.base x,by omega,_,?_,rfl⟩
  simpa only [fromByte,KLaunch.allocLoc,H.contract.same.1] using
    H.array_loc x (src c x col row h i - c.base x) (by omega)

include R in
theorem Region.fetched
    (ev : H.X.ev z = .unit d ⟨sources c p.ℓ x n col row h,.read .weak (.feed .src) v⟩) :
    H.X.fp z = (active x n row).map fun i => (none,(fromByte c p.ℓ x col row h i).2) := by
  rw [fp_unit ev]
  let ls := (active x n row).map fun i => (fromByte c p.ℓ x col row h i).2
  have heap : ∀ l ∈ ls, ∃ m o, l = .heap m o := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    obtain ⟨j,hj,b,at_,eq⟩ := R.location H hi
    obtain ⟨_,_,_,_,_,eq'⟩ := allocLoc_byte at_
    exact ⟨_,_,(Prod.mk.inj eq).2.trans eq'⟩
  have shape := H.heap_names (i:=1) (by simp [H.launches]) heap
  simp only [ls,List.map_map,Function.comp_def] at shape
  simpa only [sources,fromByte,List.map_map,Function.comp_def] using shape

include R F A in
theorem Region.clean (hi : i ∈ active x n row) (wr : H.X.Writes w)
    (hit : H.X.In w (none,(fromByte c p.ℓ x col row h i).2)) : H.X.IsInit w := by
  obtain ⟨j,hj,at_⟩ := R.location H hi
  by_contra ni
  by_cases zero : (H.X.ctaOf w).1=0
  · obtain ⟨s,who,cta⟩ := H.by_thread ni
    obtain ⟨_,_,b,hb,j',hj',at'⟩ := Prepare.confined F (cta.symm.trans zero) who wr hit
      (by rw [H.graph.space];rfl)
    rw [← (at_.same H.contract hj hj' at').1] at hb
    rcases R.kind with rfl|rfl|rfl <;> simp at hb
  have h := W15.laterWrite F A wr ni hit hj at_ zero
  rcases R.kind with rfl|rfl|rfl <;> simp at h

end Lachesis.FA4SplitContext.Tile.Strip
