import Kernels.TopkMask.RangeClear

/-! # Time of a clear after the copy path

The clear follows the two copy barriers. It has the same barrier
index as the beginning of the next row, including when the next
action starts the final reset. -/

namespace Lachesis.TopkMask.Copy.Row.HandoffAt
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t} {i : Nat}
    {r : Copy.Row T i} {e : H.E} {x : Ev (Option Nat × Loc)}
    (a : r.HandoffAt 194 e x)

private theorem quiet : Lane.Quiet a.z := by
  rw [a.last.2.2]
  exact Lane.Quiet.writes

theorem nonbar : ¬H.barAt t (T.path.pos (r.index a.j)) :=
  T.not_bar a.seen (r.last_get a.hit) a.quiet

include a in
theorem copied : ¬Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3) i := by
  have limit := T.earlier_limit a.event a.seen r.live (by unfold index; omega)
  rw [← (T.value r.live limit).2]
  exact r.copied

theorem clock (clean : ¬H.X.Failed) :
    H.barIndex t (T.path.pos (r.index a.j)) = Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (i+1) := by
  have last := a.last.1
  have inRow : r.first.length+a.j < (T.seq.atRow i).actions.length := last.le
  have hit := ((T.seq.work_get r.live inRow).symm.trans (r.last_get a.hit))
  have no : ¬Lane.exchanges a.z := by
    rintro ⟨_,_,_,_,_,h⟩
    exact a.quiet h (.inr ⟨_,_,_,rfl⟩)
  have time := weight.next hit
  rw [last,List.take_length,weight.turn (T.seq.turn r.live),ite_eq_right r.copied,
    ite_eq_right no,Nat.add_zero] at time
  have live := T.seq.valid_at r.live
  unfold assigned at live
  have width : Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i = 2 := by
    rw [Sites.width,ite_eq_left live,ite_eq_right a.copied]
  rw [T.clock clean a.seen a.event,index,(T.work_time r.live inRow.le a.seen a.event).2,
    ←time,Sites.sites,Sites.within width.ge,Sites.start_next,width]

end Lachesis.TopkMask.Copy.Row.HandoffAt
#print axioms Lachesis.TopkMask.Copy.Row.HandoffAt.copied
#print axioms Lachesis.TopkMask.Copy.Row.HandoffAt.clock
