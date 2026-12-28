import Kernels.FA4Backward.Main.PulseTickets

/-! # Initial S, dP and dV interval -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle Load.Feed

theorem initial (h : Active D t) (hw : issuing t) :
    Labeled D t ((mmaBook D t).baseAt 0) (warm D t) := by
  have lo := h.tiles.1
  unfold warm
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=24) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.value)
  refine Tagged.append ?_ (Tagged.cons (.inr ((seen72 hw (show 1 ≤ work D t from lo)).label
    (i:=0) (by decide) ?_ rfl)) (Tagged.clear (Off.one .fence)))
  refine Tagged.append ?_ (label_report hw (by decide) (i:=0)
    (fun el _ hr => ticket80 h hw el lo hr) ?_)
  refine Tagged.append ?_ (Tagged.clear Off.score1)
  refine Tagged.append ?_ (Tagged.cons (.inr ((seen88 hw lo.le).label
    (i:=1) (by decide) ?_ rfl)) (Tagged.clear (Off.one .fence)))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=16) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=8) (by decide)))
  refine Tagged.append ?_ (label_report hw (by decide) (i:=0)
    (fun el _ hr => ticket64 h hw el lo hr) ?_)
  refine Tagged.append ?_ (Tagged.clear Off.score0)
  refine Tagged.cons (.inl (Off.waitAt (p:=0) (by decide))) (Tagged.cons
    (.inr ((seen72 hw lo.le).label (i:=1) (by decide) rfl rfl)) (Tagged.clear (Off.one .fence)))
  all_goals
    try intro el
  all_goals
    simp [at72,wait72,at88,wait88,first72,initial88,Feed.usingTile,sendAt,send,
      book,page,List.mem_cons,List.not_mem_nil,reduceCtorEq,or_false,
      Bool.false_eq_true,↓reduceIte,List.length_append,List.length_cons,
      List.length_nil]
    <;> omega

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.initial
