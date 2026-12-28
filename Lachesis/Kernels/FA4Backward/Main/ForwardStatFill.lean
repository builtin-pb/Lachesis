import Kernels.FA4Backward.Main.ForwardParts

/-! # The single 512-byte completion on a statistics word -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Load.Feed
variable {z : Load.Feed}

theorem Clock.linear (ctx : Clock σ D pos (due z.ready i)) (h : Active D t)
    (stat : z.localWord = true) (hi : i < work D t) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) z.ready) i := by
  intro k bound
  have kind : z = .log ∨ z = .dot := by cases z <;> first | contradiction | simp
  have lim : k < 2 := by rcases kind with rfl|rfl <;> exact bound
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact ctx.armed h hi
      (by rintro rfl; cases stat)
  obtain ⟨u,hu,c,w,el,we⟩ := chosen_at (c:=block t) h rfl (show 13 < 16 by decide)
  have tick := stat_ticket hu w el (hi.trans_eq we.symm) stat
  let src := D.localBytes u (Load.source D u (statBuffer z) (firstTile D u+i)) 512
  obtain ⟨v,o,a,hr,own,sig⟩ := copied ctx.before hu
    (ls:=src) (ld:=sharedBytes (block u) (statBase z) 512)
    (f:=sharedBytes (block u) z.ready 8) (lf:=[]) (k:=512)
    (x:=fun v => v.unit 0 1) (y:=fun v => v.unit 0 2)
    (ctx.sent tick w) (stat_get el w tick.turn kind) (fun {_ _} sh => sh.1)
  have credit : (parts z.ready i)[0]? = some 512 := by rcases kind with rfl|rfl <;> rfl
  rw [← c]
  have step : nFull (block u) z.ready + 0 = 1 := by rw [nFull_eq,stat]; rfl
  rw [← step] at tick ⊢
  exact ⟨a,.inl (tick.completion (by rw [step]) credit hr own sig)⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.linear
