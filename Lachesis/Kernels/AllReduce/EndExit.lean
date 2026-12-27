import Kernels.AllReduce.CountOfPlans
import Kernels.AllReduce.Push.Trace
import Kernels.AllReduce.Norm.Trace

/-! # Lengths and explicit exits

A walk ends at the end of the text. Its path is live at every earlier step. Matching the endpoint of a particular run thus gives a recorded exit, including on the shorter branch of the norm. -/

namespace Lachesis.AllReduce.History
open Front Exec Lachesis.Flow

variable {S : Launches} {C : Calls} (H : History S C)

theorem bounded (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned)
    (K : PushPlans P) (N : NormPlans P) (present : ∀ t, H.Present t) (t : S.Thread) :
    (H.runs t).length ≤ 2^34 := by
  rw [← (P t).whole (aligned t) (present t)]
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact ((P t).upper (K t hp).walk).trans (K t hp).limit
  let p := N t hn
  apply ((P t).upper (p.front.join p.back)).trans
  have bound : p.saveAt ≤ 96 := by
    have limit := p.limit
    unfold Norm.afterArrival entry at limit
    split_ifs at limit <;> omega
  unfold Norm.afterGrid Norm.gridAt Norm.afterWarp Norm.afterSync Norm.atSync
  split_ifs <;> omega

private theorem Prefix.walk_exit {H : History S C} {t : S.Thread} (P : H.Prefix t)
    (present : H.Present t) (done : Exited (S.prog.env t) (P.state P.cut))
    {l : Nat} {rs : Actions} (path : P.toTrack.Path 0 l rs)
    (last : ∃ i, (i,⟨[[.exit]],[]⟩) ∈ rs) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨i,mem⟩ := last
  have le : l ≤ P.cut := le_of_not_gt (fun h => (path.at_step (Nat.zero_le _) h).1 done)
  obtain ⟨_,lt,eq⟩ := path.record mem
  obtain ⟨_,ev⟩ := P.event (lt.trans_le le) eq (k := 0) (x := .exit) ⟨0,rfl⟩
  exact ⟨_,_,present ev⟩

theorem run_exit {t : S.Thread} {z : State} (present : H.Present t) (clean : ¬H.X.Failed)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (done : Exited (S.prog.env t) z) : ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨P,rest⟩ := H.prefix_at t run.issues
  have aligned : P.Aligned := by
    intro l x ins h _
    obtain ⟨e,he⟩ := present (i := P.cut) (k := 1) (j := 0) (x := .fail)
      (by rw [ownAt,h]; rfl)
    exact clean ⟨_,_,_,_,he⟩
  rw [show (H.runs t).drop P.cut = [] by rw [P.whole aligned present,List.drop_length]] at rest
  obtain rfl : z = P.state P.cut := rest
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · obtain ⟨p⟩ := Push.trace P hp
    exact P.walk_exit present done p.walk.path ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
  obtain ⟨p⟩ := Norm.trace P hn
  apply P.walk_exit present done (p.front.join p.back).path
  unfold Norm.tail
  split
  · exact ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  · exact ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

theorem complete_exit (full : S.prog.Executes H.runs H.X)
    (complete : S.prog.Complete H.runs) (clean : ¬H.X.Failed) (t : S.Thread) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨_,run,done⟩ := complete.run (complete.not_cancels H.no_cancel) t
  exact H.run_exit (fun _ _ _ _ h => full.own_event h) clean run done

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.bounded
#print axioms Lachesis.AllReduce.History.complete_exit
