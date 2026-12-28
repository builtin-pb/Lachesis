import Kernels.FA4Backward.Main.LoadReadHost
import Kernels.FA4Backward.Main.LoadReadWitness
import Kernels.FA4Backward.Main.LoadReadRelease
import Kernels.FA4Backward.Main.LoadReadHeard
import Kernels.FA4Backward.Main.LoadReadPage

/-! # The free-page test before a refill

Even an incomplete instruction must already have passed the acquiring
test preceding the address use. The K, V and Kᵗ pages have no refill. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}


theorem channel_kind (a : Tile.Plane) : (Feed.channel a).localWord = false := by
  cases a <;> rfl

theorem repeated {a : Tile.Plane} (lt : Feed.tileNo a i < Feed.tileNo a j) :
    (Feed.channel a = .q ∨ Feed.channel a = .g ∨ Feed.channel a = .qt) ∧
    Feed.tileNo a i = i ∧ Feed.tileNo a j = j := by
  cases a <;> simp [Feed.tileNo,Feed.channel] at lt ⊢

theorem Writer.turnBound (w : Writer D H pos u a i j y) (even : block t%2 = 0)
    (rank : block u = block t+h) (hh : h < 2) :
    i < work D t := by
  have peer := (peer_indices D even rank hh).2.2.2
  have ok := w.turn
  unfold work firstTile at ok ⊢
  rw [peer] at ok
  exact ok

theorem Writer.free (w : Writer D H pos u a i j y) (path : Evidence D H pos)
    (lt : Feed.tileNo a k < Feed.tileNo a i)
    (issue : H.X.ev x = .own u (u,pos u (Feed.tensorAt D u a i j)) 0 (.issue .bulkMb)) :
    let z := Feed.channel a
    ∃ q v, H.X.ev q = .own u (u,pos u (z.pollAt true D u i)) 1
      (.acc ⟨sharedBytes (block u) (z.ready+8) 8,
        .read (.strong .acquire .cluster) (.wait (.parity (i%2 == 0))) v⟩) ∧
      (plan D H pos).wait (.mb (block u) (z.ready+8)) i q ∧ H.X.BasePath q x := by
  obtain ⟨group,_,eq⟩ := repeated lt
  have ne : Feed.channel a ≠ .kt := by rcases group with e|e|e <;> rw [e] <;> decide
  have tick := Feed.plane_ticket w.active w.role w.chosen w.turn w.split a
  dsimp only at tick
  have prior : (Feed.channel a).pollAt true D u i < Feed.tensorAt D u a i j := by
    unfold Feed.pollAt Feed.tensorAt Feed.seat Feed.sendAt
    conv => lhs; rw [← eq]
    apply Nat.add_lt_add_left
    exact tick.bounds.1
  obtain ⟨q,v,ev,ask⟩ := path.probe (z:=Feed.channel a) (b:=true) w.active w.role
    ⟨w.turn.le,fun h => (ne h).elim⟩ issue prior
  simp only [Feed.testScope,Feed.scope,channel_kind,Bool.false_eq_true,↓reduceIte] at ev
  exact ⟨q,v,ev,ask,(CausalPo.ordinary (H.po ev issue (.inl ((path.emb w.active).mono prior)))
    (by simp [tcgen05,ev]) (by simp [tcgen05,issue] <;> rfl)).base⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.free
