import Kernels.FA4Backward.Main.PulseSeat

/-! # Internal arrival sites

Index each send by the interval that contains it. A +96 send is
in the following interval, including the final release in the
epilogue. The other two intervals shifted by one are the multicast
commits of dQ and the shared dS read return. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Bundle Script

def send (D : Setup S) (t : S.Thread) (p i k : Nat) : Nat :=
  match p with
  | 64 => 4 + (if i = 0 then (a887 D t).length else (a1117 D t).length)
  | 72 => (Compute.a1723 t i ++ Compute.a1735 t ++ Compute.a1769 D t i ++
      Compute.probActs t ++ Compute.a2358 t).length + 1
  | 80 =>
    if i = 0 then Feed.g.usingTile D t 0 + 3 + (a960 D t).length + 1
    else (Issuer.a1114 D t (i-1)).length + 2 + (a1210 D t).length + 1
  | 88 => (Compute.probabilities D t i ++ Compute.lowActs t i ++
      Compute.highActs t i ++ Compute.a2697 t).length + 1
  | 96 => if i+1 < work D t then 11 else 1
  | 104 => if k = 0 then 9 else 5
  | 112 => 1
  | 120 => (Issuer.report D t 1333 112).length + 3 +
      (aK D t 1341 (Issuer.acc (work D t-1))).length + (Issuer.report D t 1376 312).length + 1
  | 144 => if i+1 < work D t then
      (Issuer.a1114 D t i ++ Issuer.a1208 D t i).length - 3
    else (Issuer.a1446 D t i).length - 5
  | 152 => 10
  | 296 => (lead D t ++ Issuer.start t ++ Issuer.leg D t).length + 5
  | 328 => (Load.drain D t (work D t-1)).length - 6
  | 336 => if i+1 < work D t then
      (Issuer.a1114 D t i ++ Issuer.a1208 D t i).length - 1
    else (Issuer.a1446 D t i).length - 3
  | 344 => (Compute.probabilities D t i ++ Compute.lowActs t i ++ Compute.highActs t i ++
      Compute.returned D t ++ Compute.writes t 132096 ++ Compute.a2735 t).length +
      (if k = 0 then 2 else if k = 1 then 1 else 3)
  | _ => 3

def sendAt (D : Setup S) (t : S.Thread) (p i k : Nat) :=
  (if p = 296 then 0 else if p = 328 then (loadBook D t).baseAt (work D t) else if p = 112 ∨ p = 120 then (mmaBook D t).baseAt (work D t)
    else (book D t p).baseAt (page p i)) + send D t p i k

structure Site (D : Setup S) (t : S.Thread) (p c i k : Nat) : Prop extends Seat D t p c k where
  turn : (if p = 104 then i+1 else i) < work D t
  single : p ∈ [112,120,296,328] → i = 0
  bounded : p ∉ [112,120,296,328] → i+1 < work D t →
    send D t p i k < ((book D t p).turn (page p i)).length

theorem Site.earlier (x : Site D t p c i k) (y : Site D t p c j k) (lt : i < j) :
    sendAt D t p i k < sendAt D t p j k := by
  have rep : p ∉ [112,120,296,328] := fun h => (Nat.not_lt_zero _ (y.single h ▸ lt))
  have next : j < work D t := by have lim := y.turn; split at lim <;> omega
  have bound := x.bounded rep (lt_of_le_of_lt lt next)
  have sep : page p i < page p j := by unfold page; split <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rep
  simp only [sendAt,ite_eq_right (show p ≠ 296 by tauto),ite_eq_right (show p ≠ 328 by tauto),
    ite_eq_right (show ¬ (p = 112 ∨ p = 120) by tauto)]
  exact lt_of_lt_of_le (Book.apart _ sep bound) (Nat.le_add_right _ _)

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Site.earlier
