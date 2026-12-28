import Kernels.FA4Backward.Main.FinalWord
import Kernels.FA4Backward.Main.Roles

/-! # Where the four epilogue issues occur on a completed main path -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {t : S.Thread} {s : Nat} {x : Grad}

theorem complete (hw : 4 ≤ warp t ∧ warp t < 12)
    (done : (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t)) :
    let front := prologue D t ++ firstAction t ::
      (Compute.before t ++ Compute.iterations D t 0 (work D t))
    ∃ m log rs pos, Trace D t m rs ∧
      (schedule (actions D) (finish D) t).Positions t 0 (H.runs t)
        (front ++ program D t) (log ++ rs ++ [exitRecord]) pos := by
  intro front
  obtain ⟨bs,pos,ok,path⟩ := done
  change Main.finish D t bs at ok
  rw [Main.finish,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2] at ok
  obtain ⟨m,log,rs,_,tr,rfl⟩ := ok
  have eq : actions D t = front ++ program D t := by
    simp only [front,actions,role,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2,
      Compute.program,List.append_assoc,List.cons_append]
  refine ⟨m,log.reverse,rs,pos,tr,?_⟩
  rw [eq,List.reverse_cons,List.reverse_append,List.reverse_reverse] at path
  exact path

theorem emitted (hw : 4 ≤ warp t ∧ warp t < 12)
    (done : (schedule (actions D) (finish D) t).Finished t (H.runs t) (actions D t))
    (selected : warp t%4 = 0) (elected : lane t = leader D t) (hx : x ≠ .q) (hs : s < 2) :
    ∃ i : Nat, ∃ u, (H.runs t)[i]? = some (Reduce.bulk D t (src t x) (dest D t x s) 4096 u) := by
  obtain ⟨_,_,_,pos,tr,index⟩ := complete hw done
  obtain ⟨_,_,_,_,_,_,_,_,issue⟩ := tr.records hx hs index
  obtain ⟨u,hit⟩ := issue selected elected
  exact ⟨_,u,hit⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.complete
#print axioms Lachesis.Backward.Main.Final.emitted
