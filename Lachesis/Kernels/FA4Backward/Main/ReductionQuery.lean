import Kernels.FA4Backward.Main.ReduceCells
import Kernels.FA4Backward.Main.ReduceSender
import Kernels.FA4Backward.Main.Roles

/-! # The dQ strip at a completed iteration

The issuer's query index is also the index in the spilling thread's
loop. Use its pair of tensor reads and the stored vector to identify
the word in the shared source of this particular reduction. -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {t u : S.Thread} {i s j : Nat} {y : Cell}

theorem complete (hw : warp t < 4)
    (done : (schedule (Main.actions D) (Main.finish D) t).Finished t (H.runs t)
      (Main.actions D t)) :
    ∃ log pos, finish D t log ∧
      (schedule (Main.actions D) (Main.finish D) t).Positions t 0 (H.runs t)
        (prologue D t ++ [firstAction t] ++ program D t) log.reverse pos := by
  obtain ⟨log,pos,ok,path⟩ := done
  change Main.finish D t log at ok
  rw [Main.finish,ite_eq_left hw] at ok
  have eq : Main.actions D t = prologue D t ++ [firstAction t] ++ program D t := by
    simp only [Main.actions,role,ite_eq_left hw,List.append_assoc,List.singleton_append]
  rw [eq] at path
  exact ⟨log,pos,ok,path⟩

theorem emitted (hw : warp t = 0)
    (done : (schedule (Main.actions D) (Main.finish D) t).Finished t (H.runs t)
      (Main.actions D t))
    (elected : lane t = leader D t) (hi : i < work D t) (hs : s < 8) :
    ∃ a : Nat, ∃ z, (H.runs t)[a]? =
      some (bulk D t (source s) (dest D t i s) 1024 z) := by
  obtain ⟨log,pos,ok,path⟩ := complete (by omega) done
  obtain ⟨p,entry⟩ := finish.at_tile ok path hi
  obtain ⟨z,hit⟩ := (entry.sent s hs).issue hw elected
  exact ⟨_,z,path.lookup hit⟩

theorem spill_component (h : Active D t) (hw : warp u < 4)
    (done : (schedule (Main.actions D) (Main.finish D) u).Finished u (H.runs u)
      (Main.actions D u))
    (ex : S.prog.Executes H.runs H.X)
    (hy : y.Valid D.c) (hx : y.x = .q)
    (hi : i < work D t) (hs : s < 8) (hj : j < 1024)
    (addr : accumulator D.c y = dest D t i s + 4*j)
    (hb : block u = block t) (slot : 4*tid u + 512*(j/512) + j%4 = j) :
    ∃ a b e r g v w, H.X.ev e = .own u (u,a) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit e ⟨[(some 1,.cell (block t) (Strips.queryWord y/4%128)
        (64+y.e%64))],.read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own u (u,b) 0 (.acc ⟨sharedBytes (block t) (source s+4*j) 4,
        .write .weak (v.loaded 4 w % 2^32)⟩) := by
  obtain ⟨log,pos,ok,path⟩ := complete hw done
  obtain ⟨p,entry⟩ := finish.at_tile ok path (show i < work D u by rwa [work_eq D hb])
  obtain ⟨e,r,g,v,w,own,read,store⟩ := entry.transfer path ex hw hs
    (show j/512 < 2 by omega) (show j%4 < 4 by omega)
  obtain ⟨_,_,strip,word⟩ := sender_indices h hy hx rfl hi hs hj addr
  have row : tid u = Strips.queryWord y/4%128 := by unfold warp at hw; omega
  have col : s*8+j/512*4+j%4 = y.e%64 := by
    have size := hy.2.2.2
    unfold Strips.queryWord at word
    omega
  rw [hb,row,col] at read
  rw [hb,slot] at store
  exact ⟨_,_,e,r,g,v,w,own,read,store⟩

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.emitted
#print axioms Lachesis.Backward.Main.Reduce.spill_component
