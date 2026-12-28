import Kernels.FA4Backward.Main.ComputeValueResponse
import Kernels.FA4Backward.Main.ComputeValueJoined

/-! # Observation of a particular earlier tensor operation

The receiving lane may be the elected lane, or a different stage
of a transfer to the same cell on another warp in its CTA. In either
case the producer is known to have gone through its tensor wait. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Compute

set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {e g : H.E} {t u : S.Thread}
  {k i j n m p s d r c pc : Nat} {pos : S.Thread → Nat → Nat} {b : Bool}
  {op : AsyncOp}

structure Heard (H : History S) (pos : S.Thread → Nat → Nat)
    (t u : S.Thread) (i j : Nat) : Prop where
  sender : H.Present t (pos t i)
  relay : ∀ {x y f g}, H.X.ev f = .own t (t,x) 0 (.fence .tcBefore) →
    H.X.ev g = .own u (u,y) 0 (.fence .tcAfter) →
    x < pos t i → pos u j < y → RelayAt H f g

theorem compute_seat (h : 4 ≤ warp t ∧ warp t < 12) : Named.Seat t 3 := by
  unfold warp at h
  exact ⟨by decide,show 128 ≤ tid t by omega,show tid t < 384 by omega⟩

theorem three (path : Load.Evidence D H pos)
    (ht : Active D t) (hu : Active D u) (same : block t = block u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (wu : 4 ≤ warp u ∧ warp u < 12)
    (past : H.Present u (pos u n)) (lt : j < n)
    (left : Named.Tag D t 3 i true) (right : Named.Tag D u 3 j true)
    (phase : Named.phase D t 3 i ≤ Named.phase D u 3 j) : Heard H pos t u i j := by
  obtain ⟨q,x,y,test,ask⟩ := passed_barrier (fun _ h => path.emb h) hu (compute_seat wu)
    right past ((path.emb hu).mono lt)
  obtain ⟨z,_,_,a,visit,ph,arrive,_,obs,_⟩ :=
    ask.heard (Nat.lt_succ_of_le phase) path.proto plan.named_arr
      (.inr (.inr ask)) ht same (compute_seat hw)
  rw [← left.same visit ph.symm] at arrive
  refine ⟨⟨_,_,_,arrive⟩,?_⟩
  intro _ _ _ _ f g lo hi
  exact ⟨a,q,H.po f arrive (.inl lo),obs,by rw [blocks,acc?,test]; rfl,H.po test g (.inl hi)⟩

theorem via_three (path : Load.Evidence D H pos)
    (ht : Active D t) (hu : Active D u) (same : block t = block u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (wu : 4 ≤ warp u ∧ warp u < 12)
    (hi : i < work D t) (hj : j < work D u) (hk : k < 5) (hs : s < 5)
    (past : H.Present u (pos u n)) (lt : stage3 D u j s < n)
    (phase : 5*i+k ≤ 5*j+s) :
    Heard H pos t u (stage3 D t i k) (stage3 D u j s) :=
  three path ht hu same hw wu past lt ⟨nofun,_,stage3_at hw hi hk⟩
    ⟨nofun,_,stage3_at wu hj hs⟩
    (by rw [stage3_phase hw hi hk,stage3_phase wu hj hs]; exact phase)

theorem via_warp {f : S.Thread → Nat}
    (sched : Meeting.Scheduled D u k pc f)
    (path : Load.Evidence D H pos)
    (past : H.Present u (pos u n)) (lt : f u < n) (same : SameWarp u t) :
    Heard H pos t u (f t) (f u) := by
  obtain ⟨pre,a,q,_,_,arrive,test,obs⟩ := sched.crossed path past lt same
  refine ⟨pre,?_⟩
  intro _ _ _ _ x y lo hi
  exact ⟨a,q,H.po x arrive (.inl lo),obs,by rw [blocks,acc?,test]; rfl,H.po test y (.inl hi)⟩

theorem Heard.published (edge : Heard H pos t u i j) (path : Load.Evidence D H pos)
    (a : Data D H pos c r d e t n (if b then .tcSt else .tcLd))
    (hu : Active D u) (drain : Drain D t n b k) (lt : k+1 < i)
    (after : H.X.ev g = .own u (u,pos u m) 0 (.fence .tcAfter)) (late : j < m) :
    H.X.BaseCause e g := by
  obtain ⟨_,f,before⟩ := drain.before path a.active edge.sender lt a.work a.payload.1.1
  have relay := edge.relay f after ((path.emb a.active).mono lt) ((path.emb hu).mono late)
  exact relay.move before a.touch.hit (by rw [H.graph.space]; simp [Launches.prog,D.ls,Vars.spaceOf]) f after

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Heard.published
