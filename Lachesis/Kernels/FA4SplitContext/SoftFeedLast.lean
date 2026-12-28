import Kernels.FA4SplitContext.SoftFeedTurns

/-! # The last pass releases the two accumulator words

There is no following score. The final commits instead use offsets
160 and 168, after the last two receives in their own half. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Tile.Matrix
open Dispatch (Location)
variable {pc x u o l j k n : Nat} {w : Port} {d : Count}
  {winner : Fin 32} {e : Env Reg Location}

private theorem skip {odd} (ne : o≠w.base+8*u) :
    Step x u l w d d (Tile.observe pc (shared x o 8) odd) :=
  (Uncounted.wait ne).step

private theorem end_pair (hu : u<2) (hw : w≠.score) :
    Track x u (k+1) w (k,j) (lastPair e winner x k k) (k+1,j) := by
  simp only [lastPair,List.append_assoc,List.cons_append,List.nil_append]
  refine .cons Uncounted.fence.step (.append (other (by omega) (by omega))
    (.append (other (by omega) (by omega)) (.cons other_full ?_)))
  interval_cases u
  · have rest : ∀ {d pc odd}, Step x 0 (k+1) w d d (Tile.observe pc (shared x 120 8) odd) :=
      fun {_ _ _} => skip (by cases w <;> decide)
    have endStep : ∀ {d pc odd}, Step x 0 (k+1) w d d
        (Tile.observe pc (shared x (128+8*1) 8) odd) :=
      fun {_ _ _} => skip (by cases w <;> decide)
    have later : Track x 0 (k+1) w (k+1,j)
        (Matrix.give e winner 2107 x 160 ++
          Tile.observe 2111 (shared x 120 8) (Phase.odd .parity (k%2)) ::
          exchange e 2113 (fun _ => 96) :: exchange e 2115 (fun _ => 256) ::
          (Matrix.sums e winner 2116 x 1 ((2*k+1)%4) (k%2) k ++
            (Matrix.give e winner 2137 x 168 ++ Matrix.give e winner 2141 x (emptyOff (2*k+1))))) (k+1,j) :=
      .append (lastTick rfl) (.cons rest (.cons Uncounted.meeting.step
        (.cons Uncounted.meeting.step (.append (sums endStep)
          (.append (other (by decide) (by decide)) other_empty)))))
    cases w with
    | score => contradiction
    | lower =>
      exact .cons (receive rfl) (.cons Uncounted.meeting.step
        (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
          (.append (sums (skip (by decide))) later))))
    | upper =>
      exact .cons (skip (by decide)) (.cons Uncounted.meeting.step
        (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
          (.append (sums (receive rfl)) later))))
  refine .cons (skip (by cases w <;> decide)) (.cons Uncounted.meeting.step
    (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
      (.append (sums (skip (by cases w <;> decide)))
        (.append (other (by decide) (by decide)) ?_)))))
  cases w with
  | score => contradiction
  | lower =>
    exact .cons (receive rfl) (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
      (.append (sums (skip (by decide))) (.append (lastTick rfl) other_empty))))
  | upper =>
    exact .cons (skip (by decide)) (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
      (.append (sums (receive rfl)) (.append (lastTick rfl) other_empty))))

theorem repeat_pair (hu : u<2) (hw : w≠.score) (bound : k+n+1=l) :
    Track x u l w (k,sent e winner (k+1)) (Matrix.rounds e winner x k k n)
      (l,sent e winner l) := by
  induction n generalizing k with
  | zero =>
    subst l
    exact end_pair hu hw
  | succ n ih =>
    rw [Matrix.rounds]
    exact (middle hu hw).append (ih (k:=k+1) (by omega))

theorem visit (hu : u<2) (hw : w≠.score) :
    Track x u (n+1) w (0,0) (Matrix.visit e winner x 0 0 n) (n+1,sent e winner (n+1)) :=
  (first_pair hu).append (repeat_pair hu hw (by omega))

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.visit
