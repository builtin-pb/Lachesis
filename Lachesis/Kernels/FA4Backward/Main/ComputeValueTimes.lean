import Kernels.FA4Backward.Main.ComputeValueTerminal
import Kernels.FA4Backward.Main.ReductionFeed
import Kernels.FA4Backward.Bounded
import Kernels.FA4Backward.Main.LoadReadBook

/-! # Positions of the tensor load and the four-byte spill

For dQ the same tensor cells and shared addresses recur in every
query turn. Record both instruction positions in that turn. In
the dK and dV epilogue the selected feature distinguishes the
two halves and the vector offset determines the store position. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script
open Compute.Logged (slot)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S}
  {t u : S.Thread} {y : Cell} {a p i k j l s : Nat}

def Times (D : Setup S) (H : History S) (u : S.Thread) (y : Cell) (l d n : Nat) : Prop :=
  ∃ log pos, (schedule (actions D) (finish D) u).Positions u 0 (H.runs u)
    (actions D u) log pos ∧
    if y.x = .q then
      let m := y.i/32-firstQuery D.c (256*l)/32
      let b := (prologue D u ++ [firstAction u]).length+3+m*Reduce.stride D u
      warp u < 4 ∧ d = pos (b+2+y.e%64/32) ∧
        n = pos (b+Reduce.leading D u+y.e%64/8*Reduce.width D u+Strips.queryWord y/512)
    else
      let b := (Load.statBook D u).baseAt (work D u) + Final.atBurst D u y.x (y.e%64/32)
      4 ≤ warp u ∧ warp u < 12 ∧ d = pos b ∧
        n = pos (b+(Strips.keyWord y/512+2))

theorem Strip.timed (b : Strip D t y.x l p a k) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs)
    (hy : y.Valid {D.c with keys := D.c.padded .k})
    (hj : j < k) (addr : accumulator D.c y = a+4*j) :
    ∃ u i n e f g v w, Active D u ∧ block u = block t ∧ Times D H u y l i n ∧
      H.X.ev e = .own u (u,i) 0 (.issue .tcLd) ∧
      H.X.ev f = .unit e ⟨[(some 1,slot y (block t))],.read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own u (u,n) 0 (.acc ⟨sharedBytes (block t) (p+4*j) 4,
        .write .weak (v.loaded 4 w % 2^32)⟩) := by
  obtain ⟨h,_,guards⟩ := b
  split at guards
  next hx =>
    obtain ⟨_,label,rfl,i,s,hi,hs,rfl,rfl⟩ := guards
    obtain ⟨u,⟨hu,hb,hw,part⟩,_⟩ := Reduce.owner h hj
    have valid : y.Valid D.c := by
      unfold Cell.Valid at hy ⊢
      rw [hx] at hy ⊢
      exact hy
    obtain ⟨log,pos,ok,path⟩ := Reduce.complete hw (Main.complete all hc hu)
    obtain ⟨z,entry⟩ := Reduce.finish.at_tile ok path (show i < work D u by rwa [work_eq D hb])
    obtain ⟨e,f,g,v,w,own,read,store⟩ := entry.transfer path all hw hs
      (show j/512 < 2 by omega) (show j%4 < 4 by omega)
    obtain ⟨_,iter,strip,word⟩ := Reduce.sender_indices h valid hx label hi hs hj addr
    have row : tid u = Strips.queryWord y/4%128 := by unfold warp at hw; omega
    have col : s*8+j/512*4+j%4 = y.e%64 := by
      have size := valid.2.2.2
      unfold Strips.queryWord at word
      omega
    rw [hb,row,col] at read
    rw [hb,part] at store
    rw [col] at own
    simp only [slot,ite_eq_left hx]
    refine ⟨u,_,_,e,f,g,v,w,hu,hb,?_,own,read,store⟩
    refine ⟨log.reverse,pos,?_,?_⟩
    · have eq : actions D u = prologue D u ++ [firstAction u] ++ Reduce.program D u := by
        simp only [actions,role,ite_eq_left hw,List.append_assoc,List.singleton_append]
      rw [eq]
      exact path
    rw [ite_eq_left hx]
    dsimp only
    rw [iter,strip,word]
    exact ⟨hw,rfl,rfl⟩
  next hx =>
    obtain ⟨lo,up,_,label,rfl,s,hs,rfl,rfl⟩ := guards
    obtain ⟨⟨u,q,r⟩,⟨hu,hb,low,high,hq,hr,part⟩,_⟩ := Final.owner h ⟨lo,up⟩ y.x hj
    obtain ⟨_,log,rs,pos,tr,index⟩ := Final.complete ⟨low,high⟩ (Main.complete all hc hu)
    obtain ⟨d,e,f,g,v,w,ordinal,own,read,store⟩ := tr.spill hu index all hy hx hs hj addr hb hq hr part
    obtain ⟨_,_,strip,word⟩ := Final.sender_indices h hy hx label hs hj addr
    have jEq : Strips.keyWord y/512=q := by
      rw [word]
      dsimp only at hq hr part
      rw [Final.offset_eq] at part
      unfold Final.src at part
      omega
    simp only [slot,ite_eq_right hx]
    refine ⟨u,_,_,e,f,g,v,w,hu,hb,?_,own,read,store⟩
    refine ⟨log ++ rs ++ [exitRecord],pos,?_,?_⟩
    · have eq : actions D u = (prologue D u ++ firstAction u ::
            (Compute.before u ++ Compute.iterations D u 0 (work D u))) ++ Final.program D u := by
        simp only [actions,role,ite_eq_right (not_lt.mpr low),ite_eq_left high,
          Compute.program,List.append_assoc,List.cons_append]
      rw [eq]
      exact index
    rw [ite_eq_right hx,jEq,strip]
    have atD : d = (Load.statBook D u).baseAt (work D u) + Final.atBurst D u y.x s := by
      rw [ordinal]
      simp only [Load.Book.baseAt,Load.Book.page,Load.statBook,Load.lead,Compute.iterations,
        List.length_append,List.length_cons,List.length_nil]
      omega
    rw [atD]
    exact ⟨low,high,rfl,rfl⟩

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Strip.timed
