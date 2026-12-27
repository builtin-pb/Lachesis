import Kernels.DeepSeekRouter.Completion
import Kernels.DeepSeekRouter.Entrance
import Kernels.DeepSeekRouter.Watch

/-! # Safety before all cluster contributions have arrived

If one thread has performed every issued event, including the acquire
of round zero when issued, it either witnesses publication by the whole
cluster or its issued sequence ends before that acquire. The same bound
leaves a valid instruction at the cut. -/

namespace Lachesis.Router.Cluster
open Front Exec Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {P : Start H t} {i : Nat}

private theorem Survey.through_wait (Y : Survey P) (hi : i ≤ Y.d.arrived t A.ℓ + 1) :
    ¬Exited (S.prog.env t) (P.state i) ∧ (P.recd i).fails = false := by
  rcases hi.lt_or_eq with lt|rfl
  · refine ⟨Y.collect.prior i lt,?_⟩
    rcases (Nat.le_of_lt_succ lt).lt_or_eq with lt|rfl
    · rcases (Y.path.path.at_step (Nat.zero_le i) lt).2 with empty|event
      · rw [empty]; rfl
      exact clean_head event
    rw [Y.record_arrive]; rfl
  exact ⟨Y.collect.valid.live,by rw [Y.record_wait]; rfl⟩

namespace Watch
variable (D : Watch H)

private theorem until_wait (missing : ¬D.Published) (ht : t.1.val = 1) (present : H.Present t) :
    (D.path t).cut ≤ (D.view t ht).d.arrived t A.ℓ + 1 := by
  by_contra! lt
  let Y := D.view t ht
  have obs := ((D.path t).agree _ lt).trans (congrArg some Y.record_wait)
  obtain ⟨w,hw⟩ := present (i:=Y.d.arrived t A.ℓ + 1) (k:=2) (j:=0)
    (x:=.acc ⟨[(S.prog.env t).round 0],.read (.strong .acquire .cluster)
      (.wait (.reached (S.prog.env t).cluSize)) (Y.s.wait.own 2)⟩)
    (by rw [ownAt,obs]; rfl)
  apply missing
  intro u hu
  obtain ⟨b,m,p,r,a,ha,post,_⟩ := H.round_wait hw hu ht obs
  have hi : b < (D.path u).cut := by
    by_contra! le
    cases ((D.path u).behind (D.clear u hu) D.frame post le).2.1
  exact ⟨b,(D.view u hu).arrive_ge hi ha,hi,_,_,_,post⟩

theorem health_early (missing : ¬D.Published) (ht : t.1.val = 1) (present : H.Present t) :
    (H.runs t).length ≤ 2^26 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  have bound := D.until_wait missing ht present
  constructor
  · rw [← (D.path t).whole (D.clear t ht) present]
    refine bound.trans ?_
    unfold Contribution.arrived Contribution.afterAtom
    split_ifs <;> decide
  intro e q k he
  obtain ⟨j,_,rfl,_⟩ := H.own he
  have aligned := (D.path t).aligned_of_present (D.clear t ht) present
  have clean := ((D.view t ht).through_wait ((aligned.seen he).le.trans bound)).2
  have hit : AllReduce.Record.Has ((D.path t).recd j) k .fail := (D.path t).own aligned he
  exact Bool.false_ne_true (clean.symm.trans (StepOut.fails_iff.mpr hit.mem))

theorem terminal (ht : t.1.val = 1) (present : H.Present t) {z}
    (tail : (D.path t).Tail z) (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    D.Published := by
  by_contra missing
  have whole := (D.path t).whole (D.clear t ht) present
  unfold History.Prefix.Tail at tail
  rw [show (H.runs t).drop (D.path t).cut = [] by rw [whole,List.drop_length]] at tail
  obtain rfl : z = (D.path t).state (D.path t).cut := tail
  obtain ⟨live,clean⟩ := (D.view t ht).through_wait (D.until_wait missing ht present)
  have err := ((D.path t).next (D.path t).cut live).resolve_left (stop _ _)
  exact Bool.false_ne_true (clean.symm.trans err.fail)

theorem published_of_exit (ht : t.1.val = 1) (exit : ∃ q k e, H.X.ev e = .own t q k .exit) :
    D.Published := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨present,ended⟩ := H.exit_last ev
  obtain ⟨z,tail⟩ := (D.path t).suffix
  have issued := (D.path t).tail_from tail (Nat.zero_le _)
  rw [(D.path t).start,List.drop_zero] at issued
  exact D.terminal ht present tail (fun _ _ => by
    rw [Valid,show (S.prog.env t).code[_]? = none from ended issued]; exact id)

end Watch
end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.Watch.health_early
#print axioms Lachesis.Router.Cluster.Watch.published_of_exit
