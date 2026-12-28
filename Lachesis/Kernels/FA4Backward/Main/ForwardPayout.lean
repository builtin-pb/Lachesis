import Kernels.FA4Backward.Main.ForwardFired
import Kernels.FA4Backward.Main.PulseReceipt
import Kernels.FA4Backward.Main.ForwardClock

/-! # Arrivals on internal object words -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Exec

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


theorem Clock.credit (ctx : Clock σ D pos r) {sc : Scope} {wr : Wr} {tx : Nat}
    (tick : Pulse.Ticket D t p c i k) (loc : Pulse.stamp p c k = .localRmw)
    (upd : (Word.internal p).upd k = .mb 1 tx)
    (hit : (actions D t)[Pulse.sendAt D t p i k]? =
      some (.signal (sharedBytes c p 8) sc wr tx))
    (paid : Passed σ D pos t (Pulse.sendAt D t p i k+1)) :
    ∃ a, (plan D σ.H pos).arr (.mb c p) i k a := by
  obtain ⟨v,a,hr,ev⟩ := fired (crossed ctx.before ctx.emb tick.active paid) hit
  exact ⟨a,.inr (.inl (Pulse.posted tick loc upd (ctx.emb _ tick.active) hr ev))⟩

theorem Clock.report (ctx : Clock σ D pos r)
    (tick : Pulse.Ticket D t p (block t+k) i 0)
    (dest : p ∈ [64,80,112,120,144,336]) (even : block t%2 = 0)
    (hit : (actions D t)[Pulse.sendAt D t p i 0]? = some (.commitBoth t p))
    (paid : Passed σ D pos t (Pulse.sendAt D t p i 0+1)) (rank : k < 2) :
    ∃ a, (plan D σ.H pos).arr (.mb (block t+k) p) i 0 a := by
  have seen := crossed ctx.before ctx.emb tick.active paid
  obtain ⟨_,o,a,hr,own,sig⟩ := bothRanks ctx.before tick.active seen hit rank
  exact ⟨a,.inr (.inl (tick.committed dest even (ctx.emb _ tick.active) hr own sig))⟩

theorem Clock.sendDS (ctx : Clock σ D pos r)
    (tick : Pulse.Ticket D t 344 (Issuer.other t) i 2)
    (hit : (actions D t)[Pulse.sendAt D t 344 i 2]? = some (Compute.copy t))
    (paid : Passed σ D pos t (Pulse.sendAt D t 344 i 2+1)) :
    ∃ a, (plan D σ.H pos).arr (.mb (Issuer.other t) 344) i 2 a := by
  have seen := crossed ctx.before ctx.emb tick.active paid
  obtain ⟨v,o,a,hr,own,sig⟩ := copied ctx.before tick.active
    (ls:=sharedBytes (block t) 132096 16384)
    (ld:=sharedBytes (Issuer.other t) (Compute.landing t) 16384)
    (f:=sharedBytes (Issuer.other t) 344 8) (lf:=[]) (k:=16384)
    (x:=fun v => v.unit 0 1) (y:=fun v => v.unit 0 2)
    seen hit (fun {_ _} sh => sh.1)
  exact ⟨a,.inr (.inl (Pulse.delivered (u:=v) tick (ctx.emb _ tick.active) hr own sig))⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.sendDS
