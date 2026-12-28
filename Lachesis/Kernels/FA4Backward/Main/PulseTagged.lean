import Kernels.FA4Backward.Main.PulseProducts
import Kernels.FA4Backward.Main.PulseFinal

/-! # Census for the internal counters in every warp -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

private theorem away {pc tx : Nat} (hp : p ∉ offsets) :
    ∀ a ∈ expect D t pc p tx, Off offsets t a :=
  Off.chosen (Off.one (.signal hp))

private theorem plane {z : Tile.Plane} {pc : Nat} :
    ∀ a ∈ tensor D t pc z i j, Off offsets t a :=
  Off.chosen (Off.one (.tile (by cases z <;> decide)))

private theorem statistic {pc : Nat} {x : Buffer} (hp : p ∉ offsets) :
    ∀ a ∈ stats D t pc x i j p, Off offsets t a :=
  Off.chosen (Off.one (.bulk hp))

private theorem input : ∀ a ∈ start D t, Off offsets t a := by
  dsimp only [start]
  refine Off.append ?_ plane
  refine Off.append ?_ (away (p:=320) (by decide))
  refine Off.append ?_ (statistic (p:=48) (by decide))
  refine Off.append ?_ (Off.cons (.poll (p:=56) (by decide)) (away (p:=48) (by decide)))
  iterate 5 refine Off.append ?_ plane
  refine Off.append ?_ (Off.cons (.poll (p:=24) (by decide)) (away (p:=16) (by decide)))
  refine Off.append ?_ (statistic (p:=32) (by decide))
  refine Off.append ?_ (Off.cons (.poll (p:=40) (by decide)) (away (p:=32) (by decide)))
  iterate 4 refine Off.append ?_ plane
  exact Off.append (Off.one .broadcast)
    (Off.cons (.poll (p:=8) (by decide)) (away (p:=0) (by decide)))

private theorem advance : ∀ a ∈ Load.step D t i, Off offsets t a := by
  dsimp only [Load.step]
  refine Off.append ?_ (statistic (p:=48) (by decide))
  refine Off.append ?_ (Off.cons (.poll (p:=56) (by decide)) (Off.cons .fence (away (p:=48) (by decide))))
  iterate 3 refine Off.append ?_ plane
  refine Off.append ?_ (Off.cons (.poll (p:=24) (by decide)) (Off.cons (.poll (p:=16) (by decide)) (away (p:=16) (by decide))))
  refine Off.append ?_ (statistic (p:=32) (by decide))
  refine Off.append ?_ (Off.cons (.poll (p:=40) (by decide)) (Off.cons .fence (away (p:=32) (by decide))))
  iterate 2 refine Off.append ?_ plane
  refine Off.append ?_ (Off.cons (.poll (p:=8) (by decide)) (Off.cons (.poll (p:=0) (by decide)) (away (p:=0) (by decide))))
  exact Off.append (Off.cons (.poll (p:=312) (by decide)) (Off.cons (.poll (p:=304) (by decide)) (away (p:=304) (by decide)))) plane

theorem wake_ticket (h : Active D t) (hw : warp t = 13) (el : lane t = leader D t) :
    Ticket D t 328 (block t) 0 0 := by
  exact ⟨⟨⟨h,by decide,by decide,fun e => False.elim (by revert e; decide),rfl,hw,el⟩,
    h.tiles.1,fun _ => rfl,fun e => False.elim (e (by decide))⟩,trivial⟩

private theorem loader (h : Active D t) (hw : warp t = 13) :
    Labeled D t (lead D t).length (Load.program D t) := by
  have through : Labeled D t (loadBook D t).pre.length
      ((loadBook D t).page (work D t-1+2)) := by
    refine Tagged.loop (b:=loadBook D t) ?_
    rintro (_|i) hi
    · exact Tagged.clear input
    dsimp only [loadBook,Book.sandwich]
    split
    · exact Tagged.clear advance
    have last : i+1 = work D t := by have := h.tiles.1; omega
    rw [last]
    unfold drain wake
    refine Tagged.append (Tagged.append (Tagged.clear (Off.append
      (Off.cons (.poll (p:=312) (by decide)) (Off.cons (.poll (p:=304) (by decide))
        (away (p:=304) (by decide)))) plane)) ?_)
      (Tagged.clear (Off.cons (.poll (p:=8) (by decide)) (Off.cons (.poll (p:=40) (by decide))
        (Off.cons (.poll (p:=312) (by decide)) (Off.cons (.poll (p:=24) (by decide))
          (Off.one (.poll (p:=56) (by decide))))))))
    refine Tagged.cons (.inl (.poll (p:=0) (by decide))) (Tagged.cons
      (.inl (.poll (p:=16) (by decide))) (Tagged.chosen fun el => ?_))
    refine (Label.post (tx:=0) (wr:=.release) (wake_ticket h hw el)
      rfl rfl (.inl ⟨rfl,rfl⟩)).atIndex ?_
    simp only [sendAt,send,ite_eq_right (show ¬(328 : Nat) = 296 by decide),loadBook,
      drain,wake,Load.waits,picked,gate,el,↓reduceIte,
      List.length_append,List.length_cons,List.length_nil]
    omega
  simpa only [loadBook,Book.page,Book.span,Load.program,Load.actions] using through

theorem tagged (h : Active D t) :
    Tagged offsets t (Label D t) (lead D t).length (role D t) := by
  unfold role
  split
  · exact reduce h (by assumption)
  split
  · exact compute h ⟨by omega,by assumption⟩
  split
  · exact issuer h (by assumption)
  split
  · exact Tagged.append (loader h (by assumption)) (Tagged.clear (Off.one .exit))
  split
  · exact Tagged.append (relay h (by assumption)) (Tagged.clear (Off.one .exit))
  exact Tagged.clear (Off.one .exit)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.tagged
