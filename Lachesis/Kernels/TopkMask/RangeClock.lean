import Kernels.TopkMask.RangeWrote
import Kernels.TopkMask.Reached

/-! # The first barrier separates staging from all key reads

Every store is in the first interval. Conversely, reaching that
barrier implies every vector store of the lane is present. -/

namespace Lachesis.TopkMask.Stage
open Front Exec VectorPass

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {t : S.Thread} {E : H.E}
  {i j e n : Nat} {rest : Actions} {o : Replies}

private theorem write_record (hi : i < (T t).seq.count)
    (shape : ((T t).seq.atRow i).actions = script t (assigned t i) Script.finish
      ((T t).seq.atRow i).meets o ++ rest) (hj : j < count t) (he : e < 4) :
    let p := (T t).seq.kPos i + 1 + writeAt t j e
    weight ((T t).seq.full.take p) = ((T t).seq.atRow i).meets ∧
      ∃ pc z, (T t).seq.full[p]? = some (pc,z) ∧ Lane.Quiet z := by
  dsimp only
  obtain ⟨z,hit,_⟩ := write t (assigned t i) ((T t).seq.atRow i).meets o hj he
  have len := (List.getElem?_eq_some_iff.mp hit).1
  have work : ((T t).seq.atRow i).actions[writeAt t j e]? =
      some (tag 220 (235+4*e) (252+4*e) (count t) j,z) := by
    rw [shape,List.getElem?_append_left len,hit]
  have bd := (List.getElem?_eq_some_iff.mp work).1
  refine ⟨?_,_,_,((T t).seq.work_get hi bd).trans work,
    Lane.free (t := t) (fun _ => stage_quiet) (List.mem_of_getElem? hit)⟩
  rw [(T t).work_weight hi bd.le,shape,List.take_append_of_le_length len.le]
  suffices h : weight ((script t (assigned t i) Script.finish ((T t).seq.atRow i).meets o).take
      (writeAt t j e)) = 0 by rw [h,Nat.add_zero]
  apply weight.silent
  exact fun _ _ h => Lane.free (t := t) (fun _ => stage_quiet) (List.mem_of_mem_take h)

theorem Wrote.clock (w : Wrote T i E t j e) (clean : ¬H.X.Failed) :
    let p := (T t).path.pos ((T t).seq.kPos i + 1 + writeAt t j e)
    ¬H.barAt t p ∧ H.barIndex t p = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i := by
  dsimp only
  obtain ⟨_,_,shape⟩ := w.staged
  obtain ⟨_,seen,_,_,_,_,eq,_⟩ := (T t).cover w.event
  obtain rfl := (T t).path.inc.injective eq
  obtain ⟨hw,_,_,hit,hq⟩ := write_record w.live shape w.visit w.lane
  have prev := (T t).counters w.live.le (fun a ha =>
    (T t).earlier_limit w.event seen (ha.trans w.live)
      (((T t).seq.increasing ha).trans (by omega)))
  refine ⟨(T t).not_bar seen hit hq,?_⟩
  rw [(T t).clock clean seen w.event,hw,prev.2]
  rfl

theorem wrote_before_bar (a : (T t).Reached n) (clean : ¬H.X.Failed)
    (hi : i < (T t).seq.count) (ht : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i ≤ n)
    (shape : ((T t).seq.atRow i).actions = script t (assigned t i) Script.finish
      ((T t).seq.atRow i).meets o ++ rest) (hj : j < count t) (he : e < 4) :
    ∃ E, Wrote T i E t j e ∧ H.X.po E a.e := by
  obtain ⟨hw,_,_,hit,hq⟩ := write_record hi shape hj he
  have prev := (T t).counters hi.le (fun b hb =>
    a.limits clean (hb.trans hi) ((Sites.start_strict _ _ hb).le.trans ht))
  refine prior_wrote T hi shape hj he (a.prior clean ?_ hit hq) a.seen a.event
  rw [hw,prev.2]
  exact ht

end Lachesis.TopkMask.Stage
#print axioms Lachesis.TopkMask.Stage.Wrote.clock
#print axioms Lachesis.TopkMask.Stage.wrote_before_bar
