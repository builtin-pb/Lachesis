import Kernels.MegaMoeEightGpus.Claim
import Kernels.MegaMoeEightGpus.OutAll

/-! # What the calls compute, for every run that ends

Every kernel of such a run has finished, and shows all that `Run.output` rests on. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {S : Launches} {C : Calls}
namespace Run
variable (X : Run S C) (hx : S.prog.Executes X.all X.H) (hc : S.prog.Complete X.all)
include hx hc

/-- **In a run that ended every thread has exited**, of writers and kernels. -/
theorem all_exited (t : Threads S) : ∃ e n q, X.H.ev e = .own t (t, n) q .exit := by
  obtain ⟨s, hr, he⟩ := hc t
  have he := he.resolve_right fun ⟨t', i, r, j, h, _⟩ => by
    obtain ⟨e, he⟩ := hx.own_event h
    obtain ⟨n, _, hq, hm⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨rec, hr, st, hs, hj⟩ := hm
    obtain ⟨z, hz⟩ := X.issues t'
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    exact h2.noCancel (X.no_cancel t') st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
  exact X.exits hr (fun i _ _ _ _ h => hx.own_event h) (fun {e t r j} h => X.no_fail hx ⟨e, t, r, j, h⟩) he

/-- **Every kernel has finished.** -/
theorem all_done : AllDone X := fun κ h => by
  have ends := X.all_exited hx hc
  obtain ⟨t⟩ := X.a_thread κ
  obtain ⟨e, n, q, he⟩ := ends ⟨κ, t⟩
  have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, mine_iff.2 (.own he)⟩
  have ok := X.no_fail hx
  exact ⟨hx, hc, ends, ok, X.all_uses, X.all_lone, X.fenced, X.all_counted, X.all_begins, X.all_slots, X.all_opened κ h b, all_totals _, all_rooms _ hx ok (X.all_opened κ h b) (X.all_begins κ h b), (X.all_right hx).1.2.1⟩

/-- So the words at the end have all that they rest on. -/
theorem all_ended : X.Ended_ where
  uses := X.all_uses
  rooms κ h _ := (X.all_done hx hc κ h).rooms
  lone := X.all_lone
  counts := X.all_counts
  slots := X.all_slots
  opened := X.all_opened
  closes κ h := World.closes X.all_uses (X.all_done hx hc κ h).opened.begins (World.experts X.all_uses) fun t => X.all_exited hx hc _
  clears κ h := World.clears_all X.all_uses (all_sums _) (X.all_done hx hc κ h).opened fun t => X.all_exited hx hc _
  ended κ h t := X.all_exited hx hc _
end Run

/-- **What the calls compute**: `Results.results`, word for word. -/
theorem results : ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds → ∀ C S, Contract C S ds → S.Admits ds →
    ∀ runs, S.prog.Runs runs → S.prog.Complete runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted → Output S C X := fun ds hd C S hC hS runs hr hc E G he ha =>
  let X : Run S C := Run.of (all := runs) ⟨ds, hC, hS, hd⟩ ⟨hr.later, hr.2⟩ he ha
  X.output (X.all_ended he hc) (X.all_done he hc)

end Lachesis.MegaMoeEightGpus
#print axioms Lachesis.MegaMoeEightGpus.results
