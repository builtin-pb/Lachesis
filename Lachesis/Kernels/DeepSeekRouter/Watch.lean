import Kernels.DeepSeekRouter.Survey
import Kernels.DeepSeekRouter.Sync.RoundPath
import Kernels.DeepSeekRouter.Grid

/-! # When are the counts fixed?

One performed event past the acquire forces every contribution to
have been performed, even in a restriction to the events done at a
putative hang. A pending acquire alone says nothing of the kind. -/

namespace Lachesis.Router.Cluster
open Front Exec Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k p m : Nat} {P : Start H t} {v : Told} {e : H.E} {x : Ev Location}

namespace Survey
variable (D : Survey P)

theorem record_arrive :
    P.recd (D.d.arrived t A.ℓ) = arrive (S:=S) t 2 778 0 D.s.arrive := by
  exact (D.early.record (by simp [earlyEvents,Sheet.events,published])).2.2

theorem record_wait :
    P.recd (D.d.arrived t A.ℓ+1) = wait (S:=S) t 3 779 0 D.s.wait := by
  exact (D.early.record (by simp [earlyEvents,Sheet.events,published])).2.2

theorem record_block :
    P.recd 42 = Dispatch.barrier (S:=S) t 1 40 D.block :=
  (D.path.path.record (by simp [headEvents,cleared])).2.2

include D in
theorem record_grid : P.recd 10 = gridWait :=
  (D.path.path.record (by simp [headEvents,Cluster.early])).2.2

theorem after10 : 10 < D.d.arrived t A.ℓ := by
  unfold Contribution.arrived Contribution.afterAtom
  split_ifs <;> decide

theorem arrive_ge (lt : i < P.cut)
    (ha : (H.runs t)[i]? = some (arrive (S:=S) t m p 0 v)) :
    D.d.arrived t A.ℓ ≤ i := by
  by_contra! before
  have eq := Option.some.inj ((P.agree _ lt).symm.trans ha)
  have mt : Warp.MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨p,0⟩ v.ins :=
    ⟨0,0,by rw [eq]; rfl⟩
  have advance := strict (P:=P) mt (fun a _ h => D.announce.prior a h) before
  rw [D.announce.valid.ordinal] at advance
  rcases (show (P.state i).meets = 0 ∨ (P.state i).meets = 1 by omega) with n|n
  · obtain rfl := same_step D.toPublisher.shuffle.valid n lt.le mt D.toPublisher.shuffle.prior
    have six : P.recd 6 = Dispatch.ballot (S:=S) t 0 4 (warp t) D.first :=
      (D.path.path.record (by simp [headEvents,Cluster.early])).2.2
    rw [six] at eq
    cases congrArg (fun r => r.own.length) eq
  obtain rfl := same_step D.cta.valid n lt.le mt D.cta.prior
  rw [D.record_block] at eq
  cases congrArg (fun r => r.own.length) eq

def Published : Prop :=
  ∃ i, D.d.arrived t A.ℓ ≤ i ∧ i < P.cut ∧ ∃ k x e, H.X.ev e = .own t (t,i) k x

theorem Published.lt {D : Survey P} (a : D.Published) : D.d.arrived t A.ℓ < P.cut := by
  obtain ⟨_,lo,hi,_⟩ := a
  exact lo.trans_lt hi

theorem Published.earlier {D : Survey P} (a : D.Published)
    (hi : i < D.d.arrived t A.ℓ) (hit : ownAt H.runs t i k j = some x) :
    ∃ e, H.X.ev e = .own t (t,i) k x := by
  obtain ⟨_,lo,_,_,_,_,ev⟩ := a
  exact H.earlier ev (.inl (hi.trans_le lo)) hit

end Survey

structure Watch (H : History g S A B) where
  frame : Frame H
  path : ∀ t, Start H t
  view : ∀ t : S.Thread, t.1.val = 1 → Survey (path t)
  clear : ∀ t : S.Thread, t.1.val = 1 → (path t).Clear

namespace Watch
variable (D : Watch H)

def Published : Prop := ∀ t ht, (D.view t ht).Published

include D in
theorem past (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (late : 10 < i) : H.PastGrid t e := by
  have lt : 10 < (D.path t).cut := by
    by_contra! le
    have eq := ((D.path t).behind (D.clear t ht) D.frame ev (le.trans late.le)).1
    omega
  exact H.past_own ev late (n:=0) (j:=0)
    (by rw [ownAt,(D.path t).agree _ lt,(D.view t ht).record_grid]; rfl)

theorem everyone (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (late : (D.view t ht).d.arrived t A.ℓ + 1 < i) : D.Published := by
  let V := D.view t ht
  have lt : V.d.arrived t A.ℓ + 1 < (D.path t).cut := by
    by_contra! le
    have eq := ((D.path t).behind (D.clear t ht) D.frame ev (le.trans late.le)).1
    exact late.not_ge (eq.trans_le le)
  have obs := ((D.path t).agree _ lt).trans (congrArg some V.record_wait)
  obtain ⟨w,hw⟩ := H.earlier ev (n:=2) (j:=0) (z:=.acc ⟨[(S.prog.env t).round 0],
    .read (.strong .acquire .cluster) (.wait (.reached (S.prog.env t).cluSize)) (V.s.wait.own 2)⟩)
    (.inl late) (by rw [ownAt,obs]; rfl)
  intro u hu
  obtain ⟨b,m,p,r,a,ha,post,_⟩ := H.round_wait hw hu ht obs
  have hi : b < (D.path u).cut := by
    by_contra! le
    cases ((D.path u).behind (D.clear u hu) D.frame post le).2.1
  exact ⟨b,(D.view u hu).arrive_ge hi ha,hi,_,_,_,post⟩

end Watch
end Lachesis.Router.Cluster
