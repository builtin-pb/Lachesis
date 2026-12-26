import Kernels.TopkMask.Schedule

/-! # Positions after the copy pass

A copied row has one encounter with the shared counter. The copy
stores have finished before these actions start. -/

namespace Lachesis.TopkMask.Copy
open Front
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {i j pc k l : Nat} {z : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

structure Row (T : H.Trace t) (i : Nat) where
  live : i < T.seq.count
  copied : ¬(T.seq.atRow i).ordinary t
  o : Replies
  last : Actions
  handoff : Handoff t i (T.seq.atRow i).phase (T.seq.atRow i).meets last
  eq : (T.seq.atRow i).actions =
    script t (assigned t i) Script.finish (T.seq.atRow i).meets o ++ last

namespace Row

theorem exists_of (T : H.Trace t) (live : i < T.seq.count)
    (copied : ¬(T.seq.atRow i).ordinary t) : Nonempty (Row T i) := by
  have h := T.seq.turn live
  rw [Turn.Correct,ite_eq_right copied] at h
  obtain ⟨o,last,shape,eq⟩ := h
  exact ⟨⟨live,copied,o,last,shape,eq⟩⟩

variable (r : Row T i)
def first := script t (assigned t i) Script.finish (T.seq.atRow i).meets r.o

noncomputable def index (j : Nat) := T.seq.kPos i + 1 + (r.first.length + j)

structure HandoffAt (r : Row T i) (pc : Nat) (e : H.E) (x : Ev (Option Nat × Loc)) where
  j : Nat
  k : Nat
  l : Nat
  z : Record
  hit : r.last[j]? = some (pc,z)
  own : (z.own[k]?).bind (·[l]?) = some x
  seen : r.index j < T.path.count
  event : H.X.ev e = .own t (t,T.path.pos (r.index j)) k x

theorem last_get (hit : r.last[j]? = some (pc,z)) :
    T.seq.full[r.index j]? = some (pc,z) := by
  have h : (T.seq.atRow i).actions[r.first.length+j]? = some (pc,z) := by
    rw [r.eq,first,List.getElem?_append_right (Nat.le_add_right _ j),
      Nat.add_sub_cancel_left,hit]
  exact (T.seq.work_get r.live (List.getElem?_eq_some_iff.mp h).1).trans h

end Row
end Lachesis.TopkMask.Copy
