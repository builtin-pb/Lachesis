import Kernels.FA4Backward.Main.PulseCast

/-! # Commits that follow the dQ issues and close the products -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle

theorem ticket336 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hi : i < work D t) (hr : r < 2) : Ticket D t 336 (block t+r) i 0 := by
  refine multicast h hw (by decide) hi
    (fun e => False.elim (by revert e; decide)) ?_ ?_ elect hr
  · intro el _ more
    have mid : i < work D t-1 := by omega
    change Pulse.send D t 336 i 0 < ((mmaBook D t).turn (i+1)).length
    simp only [Pulse.send,mmaBook,Book.sandwich,turn,a1208,reportWidth el,more,mid,
      ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
    omega
  intro el
  have lt : at352 D t (i+1) < sendAt D t 336 i 0 := by
    change (mmaBook D t).baseAt (i+1)+(wait96 D t i+1) <
      (mmaBook D t).baseAt (i+1)+Pulse.send D t 336 i 0
    by_cases mid : i+1 < work D t
    · simp only [Pulse.send,a1208,wait96,steady96,reportWidth el,mid,
        ite_eq_left (show i < work D t-1 by omega),↓reduceIte,
        List.length_append,List.length_cons,List.length_nil]
      omega
    simp only [Pulse.send,a1446,wait96,tail96,reportWidth el,mid,
      ite_eq_right (show ¬i < work D t-1 by omega),↓reduceIte,
      List.length_append,List.length_cons,List.length_nil]
    omega
  exact ⟨(seen96 hw hi (by omega)).checked (by decide)
    ((show at96 D t (i+1) < at352 D t (i+1) by unfold at96 at352; omega).trans lt),
    (seen352 hw hi (by omega)).checked (by decide) lt⟩

theorem ticket144 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hi : i < work D t) (hr : r < 2) : Ticket D t 144 (block t+r) i 0 := by
  refine multicast h hw (by decide) hi
    (fun e => False.elim (by revert e; decide)) ?_ ?_ elect hr
  · intro el _ more
    change Pulse.send D t 144 i 0 < ((mmaBook D t).turn (i+1)).length
    simp only [Pulse.send,mmaBook,Book.sandwich,turn,a1208,reportWidth el,more,
      ite_eq_left (show i < work D t-1 by omega),↓reduceIte,
      List.length_append,List.length_cons,List.length_nil]
    omega
  intro el
  apply (seen152 hw hi).checked (by decide)
  change (mmaBook D t).baseAt (i+1)+wait152 D t i <
    (mmaBook D t).baseAt (i+1)+Pulse.send D t 144 i 0
  by_cases mid : i+1 < work D t
  · simp only [Pulse.send,a1208,wait152,reportWidth el,mid,
      ite_eq_left (show i < work D t-1 by omega),↓reduceIte,
      List.length_append,List.length_cons,List.length_nil]
    omega
  simp only [Pulse.send,a1446,wait152,tail96,reportWidth el,mid,
    ite_eq_right (show ¬i < work D t-1 by omega),↓reduceIte,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem ticket112 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hr : r < 2) : Ticket D t 112 (block t+r) 0 0 :=
  multicast h hw (by decide) h.tiles.1 (fun _ => rfl)
    (fun _ no => False.elim (no (by decide))) (fun _ => trivial) elect hr

theorem ticket120 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hr : r < 2) : Ticket D t 120 (block t+r) 0 0 :=
  multicast h hw (by decide) h.tiles.1 (fun _ => rfl)
    (fun _ no => False.elim (no (by decide))) (fun _ => trivial) elect hr

theorem label_report {pc : Nat} (hw : issuing t) (dest : p ∈ [64,80,112,120,144,336])
    (s : lane t = leader D t → ∀ r < 2, Ticket D t p (block t+r) i 0)
    (loc : lane t = leader D t → n+1 = sendAt D t p i 0) :
    Labeled D t n (report D t pc p) := by
  apply Tagged.chosen
  intro el
  rw [loc el]
  exact .commit (s el) dest hw.2

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.ticket144
#print axioms Lachesis.Backward.Main.Pulse.ticket336
