import Kernels.FA4SplitContext.PrepareIsolation
import Kernels.FA4SplitContext.StreamSource
import Kernels.FA4SplitContext.PrepareBarIndex

/-! # A noninitial event carries the launch of its issuer

For an asynchronous unit touching peer shared memory, the CTA can
differ, but the launch identifier on the raw footprint is unchanged. -/

namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched}
  (H : History c S p f a) {w : H.E}

theorem by_thread (ni : ¬H.X.IsInit w) :
    ∃ t : S.Thread, H.X.thOf w = some t ∧ (H.X.ctaOf w).1 = t.1.val := by
  cases ev : H.X.ev w with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t q k v =>
    exact ⟨t,by simp [thOf,ev],by rw [ctaOf_own ev,H.cta_location]⟩
  | unit i b =>
    obtain ⟨_,_,_,hn,_,_,_,_,home,_⟩ := H.graph
    obtain ⟨t,n,u,j,r,x,_,hr,hx,hi,hb⟩ := Prog.unit_name hn ev
    have present : (ownAt H.runs t n 0 u).isSome := by
      have h := hn i
      rw [hi] at h
      simp only [Prog.evAt,Option.map_eq_some_iff] at h
      obtain ⟨x,hx,_⟩ := h
      simp [hx]
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp present
    have who : H.X.thOf w = some t := by simp [thOf,ev,Prog.ev_own hn hi hy]
    refine ⟨t,who,?_⟩
    simp only [ctaOf,ev,who,H.cta_location,home]
    cases h : b.fp.find? (fun l => H.X.space l = .shared) with
    | none => rfl
    | some l =>
      have hl := List.mem_of_find?_eq_some h
      simp only [Access.mk.injEq] at hb
      rw [hb.1] at hl
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨v,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩ :
          x ∈ (q.map (fun l => (some t.1.val,l))).unit.flatten)
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      rfl

end Lachesis.FA4SplitContext.History
