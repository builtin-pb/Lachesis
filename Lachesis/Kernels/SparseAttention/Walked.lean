import Kernels.SparseAttention.GuideProgram

/-! # Any admitted execution validates every action it issued -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}

theorem paths (he : (k.prog d).Executes H.runs H.X) (full : (k.prog d).Complete H.runs) :
    H.Paths := by
  intro t live
  obtain ⟨z,run,exit⟩ := full t
  obtain ⟨cs,script⟩ := H.scripts t
  obtain ⟨ts,n,last,_,p,_,step|⟨rfl,_⟩⟩ :=
    script.walk (fun _ _ => .all he _ _) run.issues
  · rcases exit with ex | ⟨u,i,h⟩
    · obtain ⟨_,_,hx⟩ := step
      exact (ex.no_valid _ _ hx).elim
    · exact (live ((H.issued.2.2.2.2 _ _ _ h).2 t rfl)).elim
  exact ⟨_,_,p⟩

theorem bounded (he : (k.prog d).Executes H.runs H.X) (t : Thread k) :
    (H.runs t).length ≤ 37975 * rows k + 230 ∧
    ∃ z, Run (env k d t) (env k d t).start (H.runs t) z ∧
      ((∃ y w, Valid (env k d t) z y w) ∨ Exited (env k d t) z) := by
  obtain ⟨z,issued⟩ := H.issued.1 t
  obtain ⟨cs,script⟩ := H.scripts t
  obtain ⟨_,_,_,len,_,run,step⟩ := script.walk (fun _ _ => .all he _ _) issued
  have := H.setup.tasks_length H.issued.2.2 t.1
  exact ⟨by omega,z,run,step.imp_right And.right⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.paths
