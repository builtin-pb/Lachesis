import Kernels.FA4Backward.Main.ComputeValueLoud

/-! # Matching two complete paths at an asynchronous instruction

If the second path assigned a later position, the instruction on
the first path would match a strictly earlier action of the second.
That earlier action gives the same contradiction by induction. -/

namespace Lachesis.Backward.Main
open Front Setup Script

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}
  {log log' rs : List Record} {pos pos' : Nat → Nat} {a : Act} {x : Point}

private theorem earlier (h : Active D t)
    (left : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log pos)
    (right : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log' pos')
    (ha : (actions D t)[i]? = some a)
    (vis : ∀ ⦃m r⦄, shape t a m r → ¬ Hidden t r) :
    pos' i ≤ pos i := by
  induction i using Nat.strong_induction_on generalizing a with
  | ind i ih =>
    obtain ⟨r,_,hr,sh,_⟩ := left.seen _ _ ha
    have showR := vis sh.1
    rcases right.cover _ _ hr with q|⟨j,hj,eq⟩
    · exact (showR (.quiet q.1)).elim
    by_contra! lt
    have ji := right.mono.lt_iff_lt.mp (eq.trans_lt lt)
    have atJ := List.getElem?_eq_getElem hj
    obtain ⟨_,_,seen,shapeJ,_⟩ := right.seen _ _ atJ
    rw [eq,hr] at seen
    obtain rfl := Option.some.inj seen
    have le := ih j ji atJ (fun _ _ sh' bad => showR (Hidden.action h atJ sh' shapeJ.1 bad))
    exact (left.mono ji).not_ge (eq ▸ le)

theorem Active.align (h : Active D t)
    (left : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log pos)
    (right : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log' pos')
    (ha : (actions D t)[i]? = some a)
    (vis : ∀ ⦃m r⦄, shape t a m r → ¬ Hidden t r) :
    pos i = pos' i :=
  Nat.le_antisymm (earlier h right left ha vis) (earlier h left right ha vis)

theorem Active.align_point (h : Active D t)
    (left : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log pos)
    (right : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log' pos')
    (ha : (actions D t)[i]? = some a) (hp : point a = some x) :
    pos i = pos' i :=
  h.align left right ha fun _ _ sh => Hidden.meeting sh hp

theorem Active.align_mma (h : Active D t)
    (left : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log pos)
    (right : (schedule (actions D) (finish D) t).Positions t 0 rs (actions D t) log' pos')
    {p : Product t} (ha : (actions D t)[i]? = some (.mma p)) :
    pos i = pos' i := by
  refine h.align left right ha ?_
  rintro _ _ ⟨⟨_,_,rfl⟩,_⟩ q
  cases q.1

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.align
#print axioms Lachesis.Backward.Main.Active.align_point
#print axioms Lachesis.Backward.Main.Active.align_mma
