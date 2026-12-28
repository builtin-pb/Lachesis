import Kernels.FA4Backward.Main.ReductionPath

/-! # Every word in the elected lane's source has a tensor spill

The statement includes the key and value padding. A single returned
bulk value spans all those words. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {y : Cell} {x : Grad} {l p a k j : Nat}

theorem Strip.cell (b : Strip D t x l p a k) (hj : j < k) :
    ∃ y, y.x = x ∧ y.Valid {D.c with keys := D.c.padded .k} ∧
      l ∈ labels D.c y ∧ writer D.c y l = block t ∧ accumulator D.c y = a+4*j := by
  obtain ⟨h,_,guards⟩ := b
  split at guards
  next hx =>
    subst x
    obtain ⟨_,rfl,rfl,i,s,hi,hs,rfl,rfl⟩ := guards
    obtain ⟨ok,lab,own,addr⟩ := Reduce.target h hi hs hj
    refine ⟨_,?_,Layout.stored ok,lab,own,addr⟩
    rfl
  next hx =>
    obtain ⟨_,_,_,rfl,rfl,s,hs,rfl,rfl⟩ := guards
    obtain ⟨ok,lab,own,addr⟩ := Final.target h hx hs hj
    refine ⟨_,?_,ok,lab,own,addr⟩
    rfl

theorem Strip.spill (b : Strip D t y.x l p a k)
    (done : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t))
    (ex : S.prog.Executes H.runs H.X)
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (hj : j < k) (addr : accumulator D.c y = a+4*j) :
    let loc : Loc := if y.x = .q then
        .cell (block t) (Strips.queryWord y/4%128) (64+y.e%64)
      else .cell (block t) (y.i%128) ((if y.x = .v then 128 else 384)+y.e)
    ∃ u i n e f g v w, Active D u ∧ block u = block t ∧
      H.X.ev e = .own u (u,i) 0 (.issue .tcLd) ∧
      H.X.ev f = .unit e ⟨[(some 1,loc)],.read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own u (u,n) 0 (.acc ⟨sharedBytes (block t) (p+4*j) 4,
        .write .weak (v.loaded 4 w % 2^32)⟩) := by
  intro loc
  obtain ⟨h,_,guards⟩ := b
  split at guards
  next hx =>
    obtain ⟨_,_,rfl,i,s,hi,hs,rfl,rfl⟩ := guards
    obtain ⟨u,⟨hu,hb,hw,slot⟩,_⟩ := Reduce.owner h hj
    have valid : y.Valid D.c := by
      unfold Cell.Valid at hy ⊢
      rw [hx] at hy ⊢
      exact hy
    obtain ⟨d,n,e,f,g,v,w,own,read,store⟩ :=
      Reduce.spill_component h hw (done u hu) ex valid hx hi hs hj addr hb slot
    simp only [loc,ite_eq_left hx]
    exact ⟨u,d,n,e,f,g,v,w,hu,hb,own,read,store⟩
  next hx =>
    obtain ⟨lo,up,_,_,rfl,s,hs,rfl,rfl⟩ := guards
    obtain ⟨⟨u,q,r⟩,⟨hu,hb,low,high,hq,hr,slot⟩,_⟩ := Final.owner h ⟨lo,up⟩ y.x hj
    obtain ⟨_,_,_,_,tr,index⟩ := Final.complete ⟨low,high⟩ (done u hu)
    obtain ⟨d,e,f,g,v,w,_,own,read,store⟩ :=
      tr.spill hu index ex hy hx hs hj addr hb hq hr slot
    simp only [loc,ite_eq_right hx]
    exact ⟨u,_,_,e,f,g,v,w,hu,hb,own,read,store⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Strip.cell
#print axioms Lachesis.Backward.Main.Reduction.Strip.spill
