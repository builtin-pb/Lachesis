import Kernels.DeepSeekRouter.Intake
import Kernels.DeepSeekRouter.Participation
import Kernels.DeepSeekRouter.Cluster.Head
import Kernels.DeepSeekRouter.Cluster.Barrier

/-! # The histogram publishers

Before testing any data invariant, we have a complete producer for
the cluster's contribution and can name both initial meeting sites.
Neither the old value returned by an increment nor the two halves of
the packed record are restricted. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i p m a n : Nat} {u : Told} {r : Record}

theorem release_named (t : S.Thread) (m p n : Nat) (u : Told) :
    Named (S := S) t m p 0 u (arrive (S := S) t m p n u) := by
  refine ⟨[_],rfl,?_⟩
  simp

theorem wait_named (t : S.Thread) (m p n : Nat) (u : Told) :
    Named (S := S) t m p 0 u (wait (S := S) t m p n u) := by
  refine ⟨[_],rfl,?_⟩
  simp

theorem exchange_named (t : S.Thread) (m p a : Nat) (src : Fin 32) (u : Told) :
    Named (S := S) t m p a u (exchange (S := S) t m p a src u) := by
  unfold exchange; split
  · exact Named.ballot _ _ _ _ _
  · exact Named.failed _ _ _ _ _

theorem Intake.release (t : S.Thread) (m p n : Nat) (u : Told) :
    Intake (S := S) t (arrive (S := S) t m p n u) :=
  Intake.gate (release_named t m p n u).first rfl

theorem Intake.wait (t : S.Thread) (m p n : Nat) (u : Told) :
    Intake (S := S) t (Cluster.wait (S := S) t m p n u) :=
  Intake.gate (wait_named t m p n u).first rfl

theorem Intake.bar (t : S.Thread) (m p : Nat) (u : Told) :
    Intake (S := S) t (Dispatch.barrier (S := S) t m p u) :=
  Intake.gate (Named.barrier t m p u).first rfl

theorem Intake.initial (h : u.ins 0 = some ⟨4,warp t⟩) :
    Intake (S := S) t (Dispatch.ballot (S := S) t 0 4 (warp t) u) := by
  constructor
  · intro _ _ _ _ _ _ _ _ eq; cases eq
  intro v eq
  have first := (Named.ballot (S:=S) t 0 4 (warp t) u).first
  rw [eq] at first
  rw [← (Ev.meet.inj (Option.some.inj (first.symm.trans (entry_offer t v)))).2.2]
  exact h

abbrev Start (H : History g S A B) (t : S.Thread) := H.Prefix t (Intake (S := S) t)

structure Publisher (P : Start H t) where
  first : Told
  block : Told
  d : Contribution
  reply : first.ins 0 = some ⟨4,warp t⟩
  path : Segment P.toTrack 0 (d.arrived t A.ℓ) 782 2 0 (d.retained t A.ℓ)
    (headEvents t A.ℓ first block d)

theorem publisher (P : Start H t) (ht : t.1.val = 1) : Nonempty (Publisher P) := by
  obtain ⟨u,v,d,h,_,p⟩ := head H ht (Intake.prepare H ht) P.start
  exact ⟨u,v,d,h,p⟩

namespace Publisher
variable {P : Start H t} (D : Publisher P)

theorem shuffle : Visit P 6 0 4 (warp t) D.first :=
  visit_of D.path.path (by simp [headEvents,early]) (Named.ballot _ _ _ _ _) (Intake.initial D.reply)

theorem cta : Visit P 43 1 41 0 D.block :=
  visit_of D.path.path (by simp [headEvents,cleared]) (Named.barrier _ _ _ _) (Intake.bar _ _ _ _)

theorem head_mem {i : Nat} {r : Record} (hit : (i,r) ∈ D.d.actions t A.ℓ) :
    (i,r) ∈ headEvents t A.ℓ D.first D.block D.d :=
  List.mem_append_right _ hit

end Publisher
end Lachesis.Router.Cluster
