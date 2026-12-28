import Kernels.FA4SplitContext.SoftFeedTicks

/-! # The paired score and probability rounds of the matrix warp

One half advances in each instruction range. The lower and upper
probability waits in that range both precede its score commit. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Tile.Matrix
open Dispatch (Location)
variable {pc x u l j k n : Nat} {w : Port} {d : Count}
  {winner : Fin 32} {e : Env Reg Location}

private theorem skip {o : Nat} {odd} (ne : o≠w.base+8*u) :
    Step x u l w d d (Tile.observe pc (shared x o 8) odd) :=
  (Uncounted.wait ne).step

theorem first_pair (hu : u<2) :
    Track x u l w (0,0)
      (initialScores e winner x 0 0 ++ nextScores e winner x 0 0)
      (0,sent e winner 1) := by
  have quiet : ∀ {d pc o odd}, o < 96 →
      Step x u l w d d (Tile.observe pc (shared x o 8) odd) :=
    fun {_ _ _ _} low => skip (by cases w <;> simp only [Port.base] <;> omega)
  have quiet' : ∀ {d pc odd}, Step x u l w d d (Tile.observe pc (shared x 8 8) odd) :=
    fun {_ _ _} => skip (by cases w <;> simp only [Port.base] <;> omega)
  unfold initialScores nextScores
  have base : sent e winner 0=0 := by simp [sent]
  interval_cases u
  · rw [← show (0,sent e winner 0) = (0,0) by rw [base]]
    exact (Track.cons (quiet (by decide)) (.cons other_full
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (Uncounted.scores.append (tick (k:=0) rfl)))))).append
      (.cons quiet' (.cons Uncounted.meeting.step
        ((Uncounted.scores.append (other (by decide) (by decide))).append other_empty)))
  rw [← show (0,sent e winner 0) = (0,0) by rw [base]]
  exact (Track.cons (quiet (by decide)) (.cons other_full
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (Uncounted.scores.append (other (by decide) (by decide))))))).append
    (.cons quiet' (.cons Uncounted.meeting.step
      ((Uncounted.scores.append (tick (k:=0) rfl)).append other_empty)))

private theorem low_skip (hw : w≠.score) : Track x 1 l w d (lower e winner x k k) d := by
  unfold lower
  exact .cons other_full (.cons (skip (by cases w <;> simp_all [Port.base]))
    (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
      (.cons Uncounted.meeting.step
        ((((sums (skip (by cases w <;> simp_all [Port.base]))).append
          (.cons other_full (.cons Uncounted.meeting.step .nil))).append Uncounted.scores).append
          (other (by decide) (by decide)))))))

private theorem high_skip (hw : w≠.score) : Track x 0 l w d (Matrix.upper e winner x k k) d := by
  unfold Matrix.upper
  exact .cons (skip (by cases w <;> simp_all [Port.base]))
    (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
      (((((sums (skip (by cases w <;> simp_all [Port.base]))).append other_empty).append
        Uncounted.scores).append (other (by decide) (by decide))).append other_empty)))

private theorem low_tick (hw : w≠.score) :
    Track x 0 l w (k,sent e winner (k+1)) (lower e winner x k k)
      (k+1,sent e winner (k+2)) := by
  unfold lower
  refine .cons other_full ?_
  cases w with
  | score => contradiction
  | lower =>
    exact .cons (receive rfl)
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (.cons Uncounted.meeting.step
          ((((sums (skip (by decide))).append
            (.cons other_full (.cons Uncounted.meeting.step .nil))).append Uncounted.scores).append
            (tick rfl)))))
  | upper =>
    exact .cons (skip (by decide))
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (.cons Uncounted.meeting.step
          ((((sums (receive rfl)).append
            (.cons other_full (.cons Uncounted.meeting.step .nil))).append Uncounted.scores).append
            (tick rfl)))))

private theorem high_tick (hw : w≠.score) :
    Track x 1 l w (k,sent e winner (k+1)) (Matrix.upper e winner x k k)
      (k+1,sent e winner (k+2)) := by
  unfold Matrix.upper
  cases w with
  | score => contradiction
  | lower =>
    exact .cons (receive rfl)
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (((((sums (skip (by decide))).append other_empty).append Uncounted.scores).append
          (tick rfl)).append other_empty)))
  | upper =>
    exact .cons (skip (by decide))
      (.cons Uncounted.meeting.step (.cons Uncounted.meeting.step
        (((((sums (receive rfl)).append other_empty).append Uncounted.scores).append
          (tick rfl)).append other_empty)))

theorem middle (hu : u<2) (hw : w≠.score) :
    Track x u l w (k,sent e winner (k+1)) (lower e winner x k k ++ Matrix.upper e winner x k k)
      (k+1,sent e winner (k+2)) := by
  interval_cases u
  · exact (low_tick hw).append (high_skip hw)
  exact (low_skip hw).append (high_tick hw)

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.middle
