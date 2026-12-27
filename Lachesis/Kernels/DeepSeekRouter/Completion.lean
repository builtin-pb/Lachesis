import Kernels.DeepSeekRouter.Replay
import Kernels.DeepSeekRouter.Passage

/-! # A thread that cannot take a step

Use a prefix chosen with the actual final state, since a different
continuation of a nondeterministic calculation need not have it. An
observed exit, in turn, forces every matching prefix to be complete. -/

namespace Lachesis.Router.History
open Front Exec Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {test : Record → Prop} {z : State} {n m : Nat} {rs : Actions}

theorem Prefix.ended (P : H.Prefix t test) (full : P.cut = (H.runs t).length)
    (tail : P.Tail z) (stop : ∀ r y, ¬Valid (S.prog.env t) z r y)
    (fin : P.Finishes) : Exited (S.prog.env t) (P.state P.cut) := by
  unfold Tail at tail
  rw [show (H.runs t).drop P.cut = [] by rw [full,List.drop_length]] at tail
  obtain rfl : z = P.state P.cut := tail
  by_contra live
  have err := (P.next P.cut live).resolve_left (stop _ _)
  obtain ⟨_,_,_,_,clean⟩ := fin
  exact Bool.false_ne_true ((clean live stop).symm.trans err.fail)

theorem Prefix.full_length (P : H.Prefix t test) (clear : P.Clear)
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (left : ∃ q k e, H.X.ev e = .own t q k .exit) :
    H.Present t ∧ P.cut = n := by
  obtain ⟨q,k,e,ev⟩ := left
  obtain ⟨present,ex⟩ := H.exit_last ev
  obtain ⟨y,tail⟩ := P.suffix
  have issued := P.tail_from tail (Nat.zero_le P.cut)
  rw [P.start,List.drop_zero] at issued
  have dead := ex issued
  rw [show (H.runs t).drop P.cut = [] by rw [P.whole clear present,List.drop_length]] at tail
  obtain rfl : y = P.state P.cut := tail
  exact ⟨present,(P.upper path).antisymm
    (le_of_not_gt (fun lt => (path.path.at_step (Nat.zero_le _) lt).1 dead))⟩

theorem pick (H : History g S A B) (test : S.Thread → Record → Prop)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ P : ∀ u : S.Thread, H.Prefix u (test u), (P t).Tail z := by
  classical
  obtain ⟨P,tail⟩ := H.prefix_at t (test t) run.issues
  let R (u : S.Thread) := (H.of_issued u (test u)).some
  exact ⟨Function.update R t P,by rw [Function.update_self]; exact tail⟩

def Stops (H : History g S A B) (t : S.Thread) : Prop :=
  H.Present t → ∀ z, Run (S.prog.env t) (S.prog.env t).start (H.runs t) z →
    (∀ r y, ¬Valid (S.prog.env t) z r y) → ∃ q k e, H.X.ev e = .own t q k .exit

theorem complete_exit (H : History g S A B) (full : S.prog.Executes H.runs H.X)
    (complete : S.prog.Complete H.runs) (t : S.Thread) (h : H.Stops t) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨_,run,done⟩ := complete.run (complete.not_cancels H.no_cancel) t
  exact h (fun _ _ _ _ he => full.own_event he) _ run
    (by intro r s; unfold Valid; rw [show (S.prog.env t).code[_]? = none from done]; exact id)

end Lachesis.Router.History
