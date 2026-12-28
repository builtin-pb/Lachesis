import Kernels.FA4SplitContext.CorrHeap

/-! # Partial and log writes have a unique launch and warp group
The conclusion applies also to prefixes, before establishing completion
of any individual CTA. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Location}
  {x : Buffer} {i : Nat}

theorem origin (F : Frame H) (hx : x ∈ [Buffer.part,.logs]) (hi : i < c.bytes x)
    (at_ : AtByte f.ℓ (c.base x+i) l)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ t : S.Thread, t.1.val = 1 ∧ t.2.2.val/128 = 2 ∧
      ∃ q k fp v, H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩) := by
  obtain ⟨t,who,_⟩ := H.by_thread ni
  obtain ⟨loc,mem,rfl⟩ := at_
  have place : AtByte f.ℓ (c.base x+i) (none,loc) := ⟨loc,mem,rfl⟩
  have sp : H.X.space (none,loc) = .global := by rw [H.graph.space]; rfl
  have launch : t.1.val = 0 ∨ t.1.val = 1 ∨ t.1.val = 2 := by
    have bound := t.1.isLt
    have len : S.launches.length = 3 := by rw [H.launches]; rfl
    omega
  rcases launch with ht|ht|ht
  · obtain ⟨_,_,y,hy,j,hj,there⟩ := Prepare.confined F ht who wr hit sp
    rw [(place.same H.contract hi hj there).1] at hx
    simp at hx hy
    grind
  · exact ⟨t,ht,writes_partial F ht who wr hit hx hi place⟩
  obtain ⟨_,_,y,hy,j,hj,there⟩ := H.combine_confined ht who wr hit sp
  rw [(place.same H.contract hi hj there).1] at hx
  simp at hx hy
  grind

theorem store (F : Frame H) : ∀ x ∈ [Buffer.part,.logs], ∀ i < c.bytes x,
    ∀ l, AtByte f.ℓ (c.base x+i) l →
      ∀ w, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.IsThread w := by
  intro x hx i hi l at_ w wr ni hit
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := origin F hx hi at_ wr ni hit
  exact ⟨_,_,_,_,ev⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.store
