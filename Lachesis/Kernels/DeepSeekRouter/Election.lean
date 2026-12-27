import Kernels.DeepSeekRouter.Participation
import Kernels.DeepSeekRouter.Producer.Classify
import Kernels.DeepSeekRouter.Cluster.Pair

/-! # Producer walks in an issued prefix

A first shuffle gives every lane its own warp number. Later selection
and normalization instructions can use the whole offer vector when
their waits return. -/

namespace Lachesis.Router.Producer
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {m n : Nat} {k : KLaunch}

theorem Trace.named (d : Trace g k t) (m : Nat) :
    Named (S := S) t m (site g m) (d.offer m) (d.told m) (d.meetRecord m) := by
  unfold meetRecord
  split
  · subst m; exact Named.barrier _ _ _ _
  · exact Named.ballot _ _ _ _ _

theorem Trace.allowed (d : Trace g k t) (m : Nat) :
    Allow (S := S) t (d.meetRecord m) := by
  have first := (d.named m).first
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ h
    rw [h] at first
    cases first
  · intro x ins more rest h
    unfold First at first
    rw [h] at first
    obtain ⟨eq,_,rfl⟩ := Ev.meet.inj (Option.some.inj first)
    obtain rfl := (same_place eq).2.2
    exact d.phase.groupReply
  · intro _ _ _ h
    rw [h] at first
    cases first
  · intros; unfold meetRecord; split <;> rfl

abbrev Tracks (H : History g S A B) := ∀ t : S.Thread, H.Prefix t (Allow (S := S) t)

structure Election (P : Tracks H) where
  laneTrace : ∀ t : S.Thread, t.1.val = 0 → Trace g A.ℓ t
  path : ∀ t ht, let d := laneTrace t ht
    (P t).toTrack.Walk 0 d.length (S.prog.env t).code.length (rounds t) [] d.events

variable {P : Tracks H}

namespace Election
variable (E : Election P)

theorem visit (ht : t.1.val = 0) (hm : m < rounds t) :
    let d := E.laneTrace t ht
    Visit (P t) (d.meetAt m) m (site g m) (d.offer m) (d.told m) := by
  let d := E.laneTrace t ht
  exact visit_of (E.path t ht).path (d.has_meet H ht m hm) (d.named m) (d.allowed m)

include E in
theorem plan (ht : t.1.val = 0) (hm : m < rounds t) :
    Plan (P t) (site g) m :=
  scheduled fun _ le => ⟨_,(E.visit ht (le.trans_lt hm)).found⟩

include E in
theorem sufficient (ht : t.1.val = 0) (m : Nat) : Sufficient P t m := by
  intro r _ o ins first _ sources clean
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ => clean⟩
  · intro _ _ _ _ _ _ _ _ eq
    rw [eq] at first; cases first
  · intro x y more rest eq
    unfold First at first
    rw [eq] at first
    obtain ⟨loc,_,rfl⟩ := Ev.meet.inj (Option.some.inj first)
    obtain rfl := (same_place loc).2.2
    obtain ⟨u,i,v,peer,_,sent,yes⟩ := sources 0
    have hu := peer.1.trans ht
    have z := sent.matches (E.visit hu (m:=0) (by unfold rounds; split <;> decide)).found
    refine ⟨v,yes,?_⟩
    rw [z]
    exact peer.2.2
  · intro _ _ _ eq
    rw [eq] at first; cases first

theorem width (h : Peers (S := S) t u) : rounds u = rounds t := by
  unfold rounds; rw [h.2.2]

include E in
theorem ready (ht : t.1.val = 0) (hm : m < rounds t) (le : m < n)
    (past : ∀ u, Peers (S := S) t u → Through (P u) n) :
    Ready P t (site g) m :=
  ⟨fun _ h => E.plan (h.1.trans ht) (by rwa [width h]),
   fun _ h => (past _ h).earlier le.le,
   fun _ h => (past _ h).begins le⟩

end Election
end Lachesis.Router.Producer
