import Kernels.FA4Backward.Main.PulseInitial
import Kernels.FA4Backward.Main.PulseTurn
import Kernels.FA4Backward.Main.PulseTail

/-! # Internal counter instructions of warp twelve on both ranks -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Script

theorem full (h : Active D t) (hw : issuing t) :
    Labeled D t ((lead D t).length+(Issuer.start t).length) (products D t) := by
  have positive := h.tiles.1
  have through : Labeled D t (mmaBook D t).pre.length
      ((mmaBook D t).page (work D t-1+2)) := by
    refine Tagged.loop (b:=mmaBook D t) ?_
    rintro (_|i) hi
    · exact Tagged.append (initial h hw) (Tagged.clear (Off.one (Off.waitAt (p:=320) (by decide))))
    dsimp only [mmaBook,Book.sandwich]
    by_cases mid : i < work D t-1
    · rw [ite_eq_left mid]
      exact middle h hw (show i+1 < work D t by omega)
    rw [ite_eq_right mid]
    have eq : i = work D t-1 := by omega
    subst i
    exact tail h hw (show work D t-1+1 = work D t by omega)
  simpa only [mmaBook,Book.page,Book.span,products,turns,more,
    List.length_append,List.append_assoc,List.cons_append,List.nil_append] using through

private theorem odd_report {pc : Nat} {rel : Bool} (free : p ∉ offsets) :
    ∀ a ∈ Odd.report D t pc p i rel, Off offsets t a := by
  refine Off.cons (.poll free) (Off.chosen (Off.append ?_ (Off.one (.signal free))))
  cases rel
  · simp
  exact Off.one .fence

private theorem odd : ∀ a ∈ Odd.program D t, Off offsets t a := by
  refine Off.append (Off.append (Off.append (Off.append (odd_report (p:=0) (by decide))
    (odd_report (p:=16) (by decide))) (odd_report (p:=320) (by decide))) ?_)
    (odd_report (p:=304) (by decide))
  intro a ha
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
  have step : ∀ a ∈ Odd.step D t j, Off offsets t a :=
    Off.append (Off.append (odd_report (p:=304) (by decide))
      (odd_report (p:=0) (by decide))) (odd_report (p:=16) (by decide))
  exact step _ hit

theorem issuer (h : Active D t) (hw : warp t = 12) :
    Labeled D t (lead D t).length (Issuer.program D t) := by
  unfold Issuer.program
  refine Tagged.append (Tagged.append ?_ (Pulse.close h hw)) (Tagged.clear (Off.one .exit))
  refine Tagged.append (Tagged.clear (Off.cons .alloc (Off.cons .bar (Off.one .handle)))) ?_
  unfold Issuer.leg
  split
  · exact full h ⟨hw,by assumption⟩
  exact Tagged.clear odd

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.issuer
