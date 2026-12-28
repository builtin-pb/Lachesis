import Kernels.FA4SplitContext.MatrixTensorTrack

/-! # Prefix position of a visible tensor instruction -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m pc : Nat}
  {y : Ev Location} {e : H.E}

private theorem current {s u : State} {j : Nat} (ht : t.1.val = 1)
    (run : Issues (S.prog.env t) s ((H.runs t).drop j) u)
    (pos : Track H t j s)
    (hr : (H.runs t)[i]? = some r) (le : j ≤ i) :
    ∃ s z, Track H t i s ∧ Next (S.prog.env t) s r z := by
  have len := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  rw [List.drop_eq_getElem_cons len] at run
  obtain ⟨z,next,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · cases Option.some.inj ((List.getElem?_eq_getElem len).symm.trans hr)
    exact ⟨s,z,pos,next⟩
  have small : z.pc < 5309 := by
    have h : j+1 < (H.runs t).length := Nat.lt_of_le_of_lt lt (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons h] at rest
    obtain ⟨_,step',_⟩ := rest
    exact Gate.limit (inside H ht next pos.gate.body) H ht step'
  exact current ht rest (pos.advance ht next (List.getElem?_eq_getElem len) small) hr lt
termination_by i-j

theorem track (F : Frame H) (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) (use : ¬Seed.Quiet r) :
    ∃ s z, Track H t i s ∧ Next (S.prog.env t) s r z := by
  obtain ⟨s,z,hs,le,go⟩ := Seed.boot F ht ev (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  refine current ht go ⟨⟨by rw [hs.pc]; rfl,Visit.seed hs.pc hs.kn,syncSeed hs.pc hs.kn,
    by rw [hs.pc]; rfl,?_⟩,?_,?_,?_⟩ hr le
  rotate_left
  · rw [hs.pc]; intro no; contradiction
  · rw [hs.pc]; intro no; contradiction
  · intro _ j lt low; omega
  rw [hs.pc]
  refine ⟨?_,fun bad => by contradiction⟩
  intro j lt n hit
  obtain ⟨s,u,w,h,_,_⟩ := id hit
  have vis := H.visible_before ev (lt.trans_le le) h
  obtain ⟨_,he⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨_,_,_,ge,_⟩ := Seed.boot F ht he (by
    intro r hr'
    cases Option.some.inj (hr'.symm.trans h)
    exact fun q => hit.used h ht (Gate.clean q))
  omega

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.track
