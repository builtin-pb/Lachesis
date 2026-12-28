import Kernels.FA4Backward.Main.PulseExchange
import Kernels.FA4Backward.Main.LoadReadHelpers

/-! # Compute interval census -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Compute

theorem pair_post {pc : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
    (hp : p = 72 ∨ p = 88)
    (issue : lane t = leader D t → Ticket D t p (base (block t)) i (rankSeat t))
    (loc : n+1 = sendAt D t p i (rankSeat t)) :
    Labeled D t n (signalPair D t pc p) := by
  refine Tagged.chosen fun el => ?_
  rw [loc]
  rcases hp with rfl|rfl <;> exact .post (issue el) rfl (credit (rank_lt hw)) (.inr rfl)

theorem label_prob (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i) (probabilities D t i) := by
  unfold probabilities a1723 notify
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append ?_
    (Tagged.clear (Off.cons .tcLoad (Off.one .tcLoad)))) ?_)
      (Tagged.clear Helper.probs)) (Tagged.append (Tagged.append
        (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .bar (Off.cons .fence (Off.one .fence))))))
        (pair_post hw (.inl rfl) (readyP h hw hi) ?_)) ?_)
  · exact Tagged.cons (.inl (.poll (by decide))) (Tagged.cons
      (.inr ((s_test hw hi).label (by decide) rfl (Feed.consume_parity _)))
      (Tagged.clear (Off.one .fence)))
  · unfold a1769 prior
    refine Tagged.optional fun ne => Tagged.append
      (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence))))))
      (Tagged.chosen ?_)
    intro el
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    refine (Label.post (wr:=.relaxed) (tx:=0) (staged h hw (i:=j) (by omega) el)
      rfl (credit (rank_lt hw)) (.inr rfl)).atIndex ?_
    change (statBook D t).baseAt (j+1)+11 =
      (statBook D t).baseAt (j+1) + (if j+1 < work D t then 11 else 1)
    rw [ite_eq_left hi]
  · change _ = (statBook D t).baseAt i + Pulse.send D t 72 i (rankSeat t)
    simp only [Pulse.send,a1723,List.length_append,Nat.add_assoc]
  exact Tagged.clear (Off.optional (Off.one (.signal (by decide))))

theorem label_low (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i+(probabilities D t i).length) (lowActs t i) := by
  unfold lowActs a2375
  refine Tagged.append (Tagged.append (Tagged.append ?_
    (Tagged.clear Helper.inputs)) (Tagged.clear Helper.chunks)) (Tagged.clear (Off.one .tcStore))
  exact Tagged.cons (.inl (.poll (by decide))) (Tagged.cons
    (.inr ((dp_test hw hi).label (by decide) (by simp [dpAt,Nat.add_assoc]) (Feed.consume_parity _)))
    (Tagged.clear (Off.one .fence)))

theorem label_high (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i+(probabilities D t i ++ lowActs t i).length) (highActs t i) := by
  unfold highActs Compute.reuse
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.clear Helper.stored) ?_)
    (Tagged.clear (Off.optional Helper.writes))) (Tagged.clear (Off.optional Helper.writes))
  exact Tagged.cons (.inr ((ds_test hw hi).label (by decide)
    (by simp only [dsAt,dsIndex,Nat.add_assoc]) (Feed.produce_parity _))) (Tagged.clear (Off.one .fence))

theorem label_compute (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i) (Compute.iteration D t i) := by
  unfold Compute.iteration returned Compute.send
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append (Tagged.append
    (label_prob h hw hi) (label_low hw hi)) (label_high hw hi))
      (Tagged.append (Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .warpBarrier (Off.cons .fence (Off.one .fence))))))
        (pair_post hw (.inr rfl) (readyDS h hw hi) ?_))) (Tagged.clear Helper.writes))
    (Tagged.append (Tagged.clear (Off.append (Off.one .bar)
      (Off.optional (Off.one (.signal (by decide)))))) ?_)
  · change _ = (statBook D t).baseAt i + Pulse.send D t 88 i (rankSeat t)
    simp only [Pulse.send,List.length_append,Nat.add_assoc]
  have eq := exchange h hw hi
  simp only [Pulse.send,returned,List.length_append,Nat.add_zero,Nat.add_assoc] at eq ⊢
  exact eq

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.label_compute
