import Kernels.FA4Backward.Main.ReductionQuery
import Kernels.FA4Backward.Main.FinalIssued
import Kernels.FA4Backward.Main.Reduction

/-! # From a caller's label to an RMW event in a completed main launch

Each selected instruction transfers a strip of words. The same strip
describes the input of the unit and the output of its source lanes.
No order is imposed on the updates of different instructions. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {y : Cell} {x : Grad} {l p a k j : Nat} {ls : List Loc}

/-- Guards and arguments at the elected lane. The label and the
entire strip are fixed before choosing an element within the strip. -/
def Strip (D : Setup S) (t : S.Thread) (x : Grad) (l p a k : Nat) : Prop :=
  Active D t ∧ lane t = leader D t ∧
  if x = .q then
    warp t = 0 ∧ pairX D t = l ∧ k = 1024 ∧
    ∃ i s, i < work D t ∧ s < 8 ∧ p = Reduce.source s ∧ a = Reduce.dest D t i s
  else
    4 ≤ warp t ∧ warp t < 12 ∧ warp t%4 = 0 ∧ Load.pack D t%2 = l ∧ k = 4096 ∧
    ∃ s < 2, p = Final.src t x ∧ a = Final.dest D t x s

theorem located (D : Setup S) (hy : y.Valid D.c) (hl : l ∈ labels D.c y) :
    ∃ t p a k j, Strip D t y.x l p a k ∧ j < k ∧
      accumulator D.c y = a + 4*j ∧ writer D.c y l = block t := by
  by_cases hx : y.x = .q
  · obtain ⟨⟨t,i,s,j⟩,⟨h,hw,el,lab,hi,hs,hj,addr⟩,_⟩ := Reduce.sender D hy hx hl
    have own := (Reduce.sender_indices h hy hx lab hi hs hj addr).1
    refine ⟨t,Reduce.source s,Reduce.dest D t i s,1024,j,⟨h,el,?_⟩,hj,addr,own⟩
    rw [ite_eq_left hx]
    exact ⟨hw,lab,rfl,i,s,hi,hs,rfl,rfl⟩
  obtain ⟨⟨t,s,j⟩,⟨h,lo,hi,sel,el,lab,hs,hj,addr⟩,_⟩ :=
    Final.sender D (Layout.stored hy) hx hl
  have own := (Final.sender_indices h (Layout.stored hy) hx lab hs hj addr).1
  refine ⟨t,Final.src t y.x,Final.dest D t y.x s,4096,j,⟨h,el,?_⟩,hj,addr,own⟩
  rw [ite_eq_right hx]
  exact ⟨lo,hi,sel,lab,rfl,s,hs,rfl,rfl⟩

theorem Strip.issue (b : Strip D t x l p a k)
    (done : (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t)) :
    ∃ n : Nat, ∃ u, (H.runs t)[n]? = some (Reduce.bulk D t p a k u) ∧
      D.c.base (.accum x) ≤ a ∧ a+4*k ≤ D.c.base (.accum x)+D.c.bytes (.accum x) := by
  obtain ⟨h,el,guards⟩ := b
  split at guards
  next hx =>
    subst x
    obtain ⟨hw,_,rfl,i,s,hi,hs,rfl,rfl⟩ := guards
    obtain ⟨n,u,hit⟩ := Reduce.emitted hw done el hi hs
    obtain ⟨lo,up,_⟩ := Reduce.inside h hi hs
    exact ⟨n,u,hit,lo,up⟩
  next hx =>
    obtain ⟨lo,hi,sel,_,rfl,s,hs,rfl,rfl⟩ := guards
    obtain ⟨n,u,hit⟩ := Final.emitted ⟨lo,hi⟩ done sel el hx hs
    obtain ⟨low,up,_⟩ := Final.inside h hx hs
    exact ⟨n,u,hit,low,up⟩

theorem produced (D : Setup S)
    (done : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t))
    (ex : S.prog.Executes H.runs H.X)
    (hy : y.Valid D.c) (hl : l ∈ labels D.c y)
    (bytes : bytesAt D.A.ℓ (accumulator D.c y) 4 = some ls) :
    ∃ t p a k j, ∃ n : Nat, ∃ u o r e,
      Strip D t y.x l p a k ∧ j < k ∧ accumulator D.c y = a+4*j ∧
      writer D.c y l = block t ∧
      (H.runs t)[n]? = some (Reduce.bulk D t p a k u) ∧
      H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) ∧
      H.X.ev r = .unit o ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (u.unit 0 0)⟩ ∧
      H.X.ev e = .unit o (Bulk.update (D.localBytes t a (4*k)) add
        (u.unit 0 0) (u.unit 0 (j+1)) j) ∧
      H.X.fp e = ls.map (none,·) ∧
      (∀ z, (u.unit 0 0).part 32 j = some z → H.Contribution ls (writer D.c y l) z e) ∧
      ∀ o' w, H.X.ev o' = .own t (t,n) 0 (.issue .bulkGroup) →
        H.X.issueOf w = some o' → H.X.Writes w → H.X.Overlap w e → w = e := by
  obtain ⟨t,p,a,k,j,b,hj,addr,owner⟩ := located D hy hl
  obtain ⟨n,u,hit,lo,up⟩ := b.issue (done t b.1)
  rw [addr] at bytes
  obtain ⟨o,r,e,own,read,upd,fp,contrib,unique⟩ := event b.1 ex hit lo up hj bytes
  exact ⟨t,p,a,k,j,n,u,o,r,e,b,hj,addr,owner,hit,own,read,upd,fp,
    by rw [owner]; exact contrib,unique⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.produced
