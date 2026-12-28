import Kernels.FA4Backward.Main.LoadReadHelpers

/-! # Statistics polls and returns in compute warps -/

namespace Lachesis.Backward.Main.Load
open Front Setup Main.Compute

set_option maxHeartbeats 1350000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}

theorem Label.move {a : Act} {j : Nat} (h : Label D t i a) (eq : j=i) : Label D t j a :=
  eq.symm ▸ h

private theorem statistic_poll (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (z : Feed) (stat : z.localWord = true) :
    Label D t ((statBook D t).baseAt i+z.usingTile D t i) (ctaWait t z.ready (i%2)) := by
  have valid : z.Valid false (work D t) i := ⟨hi, by intro e; subst z; contradiction⟩
  have who : z.roleOf false t := by simpa [Feed.roleOf,stat] using hw
  have w := Label.poll h who valid
  have ne : z ≠ .qt := by intro e; subst z; contradiction
  simpa only [ctaWait,Feed.consume_parity,Feed.pollAt,Feed.pageStart,Feed.book,Feed.sectionNo,
    Feed.slot,Feed.poll,Feed.testScope,or_true,true_or,Feed.offset,Feed.phase,Bool.not_false,Bool.false_eq_true,
    ite_eq_right ne,stat,↓reduceIte] using w

private theorem label_prob (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i) (probabilities D t i) := by
  unfold probabilities a1723 notify
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append ?_
    (Tagged.clear (Off.cons .tcLoad (Off.one .tcLoad)))) (Tagged.clear (Helper.step1 (by decide))))
      (Tagged.clear Helper.probs)) (Tagged.append (Tagged.append ?_ (Tagged.clear
        (Helper.pair (by decide)))) ?_)
  · exact Tagged.cons (.inr (statistic_poll h hw hi .log rfl))
      (Tagged.clear (Off.cons (.poll (by decide)) (Off.one .fence)))
  · exact Tagged.clear (Off.cons .tcWait (Off.cons .fence (Off.cons .bar (Off.cons .fence (Off.one .fence)))))
  refine Tagged.optional fun e => Tagged.one ?_
  have post := Label.release (Feed.release_ticket (z:=.log) h hw e hi rfl) rfl
  refine post.move ?_
  simp only [Feed.sendAt,Feed.pageStart,Feed.book,Feed.localWord,Feed.sectionNo,Feed.send,
    Feed.sendBack,reduceCtorEq,Bool.false_eq_true,↓reduceIte,probabilities,a1723,notify,
    releaseRow,gate,e,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem label_low (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i+(probabilities D t i).length) (lowActs t i) := by
  rw [lowActs,List.append_assoc,List.append_assoc,← List.append_assoc (a2392 t)]
  refine Tagged.append ?_ (Tagged.clear Helper.lowRest)
  exact Tagged.cons (.inr (statistic_poll h hw hi .dot rfl))
    (Tagged.clear (Off.cons (.poll (by decide)) (Off.one .fence)))

theorem label_compute (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) :
    Labeled D t ((statBook D t).baseAt i) (Compute.iteration D t i) := by
  unfold Compute.iteration Compute.send a2735
  refine Tagged.append (Tagged.append (Tagged.append (Tagged.append (Tagged.append
    (label_prob h hw hi) (label_low h hw hi)) (Tagged.clear (Helper.upper (by decide))))
      (Tagged.clear (Helper.returned (by decide)))) (Tagged.clear Helper.writes))
    (Tagged.append (Tagged.append (Tagged.clear (Off.one .bar)) ?_)
      (Tagged.clear (Helper.exchange (by decide))))
  refine Tagged.optional fun e => Tagged.one ?_
  have post := Label.release (Feed.release_ticket (z:=.dot) h hw e hi rfl) rfl
  refine post.move ?_
  simp only [Feed.sendAt,Feed.pageStart,Feed.book,Feed.localWord,Feed.sectionNo,Feed.send,
    Feed.sendBack,reduceCtorEq,Bool.false_eq_true,↓reduceIte,List.length_append,List.length_cons,
    List.length_nil]
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_compute
