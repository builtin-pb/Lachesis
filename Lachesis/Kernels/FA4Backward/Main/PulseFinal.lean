import Kernels.FA4Backward.Main.PulseBody

/-! # The final compute credit and the two one-time waits -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

theorem ready (hp : p = 112 ∨ p = 120) :
    Labeled D t n (Final.ready t p) := by
  rcases hp with rfl|rfl
  · exact Tagged.append (Tagged.cons (.inr (.once (p:=112) (by decide)))
      (Tagged.clear (Off.one .fence))) (Tagged.optional fun _ =>
        Tagged.cons (.inr (.once (p:=328) (by decide))) (Tagged.clear (Off.one .fence)))
  exact Tagged.append (Tagged.cons (.inr (.once (p:=120) (by decide)))
    (Tagged.clear (Off.one .fence))) (Tagged.optional fun no => False.elim (by revert no; decide))

theorem last (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Labeled D t ((statBook D t).baseAt (work D t)) (Final.program D t) := by
  unfold Final.program Final.path Final.opening Final.release Final.k1 Final.v1
  refine Tagged.append (Tagged.append ?_ (Tagged.clear (Off.append
    (Off.append Off.sync Off.issue) (Off.append (Off.append Off.finish (Off.one .fence)) (Off.one .bar)))))
    (Tagged.clear (Off.one .exit))
  refine Tagged.append (Tagged.append (Tagged.append ?_ (Tagged.clear Off.burst))
    (Tagged.clear (Off.append (Off.append Off.sync Off.issue) Off.sync))) (Tagged.clear Off.burst)
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append (Tagged.append
    (Tagged.chosen ?_) (ready (by decide))) (Tagged.clear Off.burst))
    (Tagged.clear (Off.append (Off.append Off.sync Off.issue) Off.sync))) (Tagged.clear Off.burst))
    (Tagged.append (Tagged.clear (Off.append Off.sync Off.issue))
      (Tagged.append (Tagged.clear Off.finish) (ready (by decide))))
  intro el
  have lo := h.tiles.1
  have hi : work D t-1 < work D t := by omega
  refine (Label.post (tx:=0) (wr:=.relaxed) (staged h hw hi el)
    rfl (credit (rank_lt hw)) (.inr rfl)).atIndex ?_
  change _ = (statBook D t).baseAt (work D t-1+1) + (if work D t-1+1 < work D t then 11 else 1)
  rw [Nat.sub_add_cancel lo,ite_eq_right (lt_irrefl _)]

theorem compute (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Labeled D t (lead D t).length (Compute.program D t) := by
  unfold Compute.program
  refine Tagged.append (Tagged.clear Helper.before) ?_
  rw [← List.length_append]
  exact Tagged.append (Tagged.loop (b:=statBook D t) (k:=work D t)
    (fun _ hi => label_compute h hw hi)) (last h hw)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.compute
