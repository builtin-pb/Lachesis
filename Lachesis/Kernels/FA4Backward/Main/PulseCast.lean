import Kernels.FA4Backward.Main.PulseChecks
import Kernels.FA4Backward.Main.LoadReadUnits

/-! # One elected issuer, one commit, two ranks -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle

theorem reportWidth {pc : Nat} (el : lane t = leader D t) :
    (report D t pc p).length = 2 := by simp [report,picked,gate,el]

theorem multicast (h : Active D t) (hw : issuing t)
    (dest : p ∈ [64,80,112,120,144,336]) (hi : (if p = 104 then i+1 else i) < work D t)
    (once : p ∈ [112,120,296,328] → i = 0)
    (lim : lane t = leader D t → p ∉ [112,120,296,328] → i+1 < work D t →
      Pulse.send D t p i 0 < ((book D t p).turn (page p i)).length)
    (prior : lane t = leader D t → Needs p i 0 (Checked D t (sendAt D t p i 0)))
    (el : lane t = leader D t) (hr : r < 2) :
    Ticket D t p (block t+r) i 0 := by
  refine ⟨⟨?_,hi,once,lim el⟩,prior el⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
  rcases dest with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨h,by decide,by decide,fun e => False.elim (by revert e; decide),
      ?_,hw.1,el⟩
    change block t = base (block t+r)
    have ev := hw.2
    unfold base
    omega

theorem ticket64 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hi : i < work D t) (hr : r < 2) : Ticket D t 64 (block t+r) i 0 := by
  refine multicast h hw (by decide) hi
    (fun e => False.elim (by revert e; decide)) ?_ ?_ elect hr
  · intro el _ _
    change Pulse.send D t 64 i 0 < ((mmaBook D t).turn i).length
    cases i with
    | zero =>
      simp only [Pulse.send,mmaBook,Book.sandwich,warm,reportWidth el,↓reduceIte,
        List.length_append,List.length_cons,List.length_nil]
      omega
    | succ j =>
      simp only [Pulse.send,mmaBook,Book.sandwich,turn,a1114,reportWidth el,
        ite_eq_left (show j < work D t-1 by omega),Nat.add_one_ne_zero,↓reduceIte,
        List.length_append,List.length_cons,List.length_nil]
      omega
  intro _
  apply (seen72 hw hi.le).checked (by decide)
  change at72 D t i < (mmaBook D t).baseAt i + Pulse.send D t 64 i 0
  cases i with
  | zero =>
    simp only [at72,wait72,Pulse.send,↓reduceIte,Nat.zero_sub]
    omega
  | succ j =>
    have b := (List.getElem?_eq_some_iff.mp (get72 hi.le)).1
    exact lt_of_lt_of_le (Book.apart (mmaBook D t) (Nat.lt_succ_self j) b)
      (Nat.le_add_right _ _)

theorem ticket80 (h : Active D t) (hw : issuing t) (elect : lane t = leader D t)
    (hi : i < work D t) (hr : r < 2) : Ticket D t 80 (block t+r) i 0 := by
  refine multicast h hw (by decide) hi
    (fun e => False.elim (by revert e; decide)) ?_ ?_ elect hr
  · intro el _ _
    change Pulse.send D t 80 i 0 < ((mmaBook D t).turn i).length
    cases i with
    | zero =>
      simp only [Pulse.send,mmaBook,Book.sandwich,warm,Feed.usingTile,reportWidth el,
        ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
      omega
    | succ j =>
      simp only [Pulse.send,mmaBook,Book.sandwich,turn,a1208,reportWidth el,
        ite_eq_left (show j < work D t-1 by omega),Nat.add_one_ne_zero,↓reduceIte,
        List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
      omega
  intro _
  apply (seen88 hw hi.le).checked (by decide)
  change at88 D t i < (mmaBook D t).baseAt i + Pulse.send D t 80 i 0
  cases i with
  | zero =>
    simp only [at88,wait88,Pulse.send,↓reduceIte,initial88]
    omega
  | succ j =>
    simp only [at88,wait88,Pulse.send,Feed.usingTile,a1114,
      ite_eq_left (show j < work D t-1 by omega),Nat.add_one_ne_zero,↓reduceIte,
      List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
    omega

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.ticket80
