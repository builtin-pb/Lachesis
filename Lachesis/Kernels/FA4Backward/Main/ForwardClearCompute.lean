import Kernels.FA4Backward.Main.ForwardClearRelay
import Kernels.FA4Backward.Main.ForwardStaff
import Kernels.FA4Backward.Main.PulseBody

/-! # From probabilities through dS publication

The probability prefix is strictly shorter than the turn. In
particular its credit for the previous tile's dS never depends
on that tile's dS-free reply. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Compute

private theorem pair_post {pc : Nat} : Clear σ D pos t n (signalPair D t pc p) := by
  exact Tagged.chosen fun _ => .post

theorem Clock.prob (ctx : Clock σ D pos (8*i+3)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Clear σ D pos t ((statBook D t).baseAt i) (probabilities D t i) := by
  unfold probabilities a1723 notify
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append ?_
    (Tagged.clear (Off.cons .tcLoad (Off.one .tcLoad)))) ?_)
      (Tagged.clear Helper.probs)) (Tagged.append (Tagged.append
        (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .bar (Off.cons .fence (Off.one .fence))))))
        pair_post) (Tagged.optional fun _ => Tagged.one .post))
  · refine Tagged.cons (.inr (ctx.load (z:=.log) (b:=false) (i:=i) h hw ⟨hi,by simp⟩ ?_ rfl))
      (Tagged.cons (.inr (ctx.pulse h (.score i hw) hi (by simp)
        (Pulse.s_test hw hi).hit ?_ rfl)) (Tagged.clear (Off.one .fence)))
    · intro j hj
      change j+1 = i+1 at hj
      change 8*j < 8*i+3
      omega
    · intro j hj
      change 8*j+2 < 8*i+3
      omega
  unfold a1769 prior
  exact Tagged.optional fun _ => Tagged.append
    (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence))))))
    (Tagged.chosen fun _ => .post)

theorem Clock.low (ctx : Clock σ D pos (8*i+6)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Clear σ D pos t ((statBook D t).baseAt i+(probabilities D t i).length) (lowActs t i) := by
  unfold lowActs a2375
  refine Tagged.append (Tagged.append (Tagged.append ?_
    (Tagged.clear Helper.inputs)) (Tagged.clear Helper.chunks)) (Tagged.clear (Off.one .tcStore))
  refine Tagged.cons (.inr (ctx.load (z:=.dot) (b:=false) (i:=i) h hw ⟨hi,by simp⟩ ?_ rfl))
    (Tagged.cons (.inr (ctx.pulse h (.grad i hw) hi (by simp)
      (Pulse.dp_test hw hi).hit ?_ (by simp [checkAt,Pulse.dpAt,Nat.add_assoc])))
      (Tagged.clear (Off.one .fence)))
  · intro j hj
    change j+1 = i+1 at hj
    change 8*j < 8*i+6
    omega
  · intro j hj
    change 8*j+2 < 8*i+6
    omega

theorem Clock.high (ctx : Clock σ D pos (8*i+6)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Clear σ D pos t ((statBook D t).baseAt i+(probabilities D t i ++ lowActs t i).length)
      (highActs t i) := by
  unfold highActs reuse
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.clear Helper.stored) ?_)
    (Tagged.clear (Off.optional Helper.writes))) (Tagged.clear (Off.optional Helper.writes))
  refine Tagged.cons (.inr (ctx.pulse h (.exchange i hw) hi.le (fun _ => hi)
    (Pulse.ds_test hw hi).hit ?_ ?_)) (Tagged.clear (Off.one .fence))
  · intro j hj
    change 8*(j+1)+5 < 8*i+6
    omega
  simp only [checkAt,Pulse.dsAt,Pulse.dsIndex,Nat.add_assoc]

theorem Clock.compute (ctx : Clock σ D pos (8*i+6)) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Clear σ D pos t ((statBook D t).baseAt i) (Compute.iteration D t i) := by
  unfold Compute.iteration Compute.returned Compute.send a2735
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append (Tagged.append
    ((ctx.lower (s:=8*i+3) (by omega)).prob h hw hi) (ctx.low h hw hi)) (ctx.high h hw hi))
      (Tagged.append (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence))))))
        pair_post)) (Tagged.clear Helper.writes))
    (Tagged.append (Tagged.append (Tagged.clear (Off.one .bar))
      (Tagged.optional fun _ => Tagged.one .post)) ?_)
  exact Tagged.optional fun _ => Tagged.cons (.inl .fence)
    (Tagged.cons (.inr .post) (Tagged.cons (.inr .post) (Tagged.one .exchange)))

theorem Clock.stat (ctx : Clock σ D pos (8*i+(if b then 3 else 6))) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i ≤ work D t) :
    Passed σ D pos t (edgeAt (statBook D) i (statEnd D b i) t) := by
  refine cross ctx.before ctx.emb (stat_band D b i)
    (fun {_} _ w => stat_path D w b)
    (fun {_} hu w _ lt poll => ctx.start hu (stat_exact D w.1) rfl Helper.before lt poll)
    ?_ ?_ h ⟨hw,hi⟩
  · intro u hu w j hj
    exact (ctx.lower (s:=8*j+6) (by split <;> omega)).compute hu w.1 (hj.trans_le w.2)
  intro u hu w
  unfold statEnd
  split
  · exact Tagged.chosen fun _ => .post
  next ne =>
    have lt := w.2.lt_of_ne ne
    cases b
    · exact ctx.compute hu w.1 lt
    exact ctx.prob hu w.1 lt

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.stat
