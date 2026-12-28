import Kernels.FA4Backward.Main.ForwardLateAt
import Kernels.FA4Backward.Main.ForwardExchange

/-! # Every required internal phase is paid by the indicated cut -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


theorem Clock.pulseDue {q : Nat}
    (ctx : Clock σ D pos (due p j (block t))) (h : Active D t)
    (path : Circuit t p m q c i k)
    (hi : m ≤ work D t) (last : p = 104 → m < work D t) (label : j+1 = m) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) p) j := by
  have live : j < work D t := by omega
  cases path with
  | score i hw =>
    exact Clock.products0 (p:=64) ctx h live (.inl rfl)
  | grad i hw =>
    exact Clock.products0 (p:=80) ctx h live (.inr rfl)
  | query i hw =>
    exact Clock.products1 (p:=144) ctx h live (.inr rfl)
  | exchange i hw =>
    exact Clock.returnAll ctx h (by rw [label]; exact last rfl)
  | home i hw =>
    exact Clock.products1 (p:=336) ctx h live (.inl rfl)
  | relay i hw =>
    exact Clock.delivered (i:=j) ctx h live
  | scoreFree i hw =>
    exact Clock.ranked (p:=72) h hw.2 live
      (fun {_} hu w step el => Clock.returnP (i:=j) ctx hu w step el) rfl
  | gradFree i hw =>
    exact Clock.ranked (p:=88) h hw.2 live
      (fun {_} hu w step el => Clock.returnDS (i:=j) ctx hu w step el) rfl
  | queryFree i hw =>
    exact Clock.retiredAll (i:=j) ctx h hw.2 live
  | localDS i hw =>
    exact Clock.ranked (p:=96) h hw.2 live
      (fun {_} hu w step el => Clock.releaseDS (i:=j) ctx hu w step el) rfl
  | remoteDS i hw =>
    exact Clock.relayAll (i:=j) ctx h hw.2 live

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.pulseDue
