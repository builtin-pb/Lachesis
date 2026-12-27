import Kernels.SparseAttention.OutputSchedule
import Kernels.SparseAttention.CancelRetry
import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.Soft

/-! # Every grid row has an active owner

Use the CTA's own row if it ran. Otherwise completeness supplies a
successful cancellation, and the request at that position belongs to
the cancelling CTA's list. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {r s p I : Nat}
  {jobs : List Nat} {t u : Thread k}

namespace Output

theorem visit (h : Jobs k s jobs) (mem : r ∈ s :: gains k jobs) :
    ∃ n i, Visit k s p I jobs r n i := by
  induction h generalizing p I with
  | @stop s _ _ a =>
    have eq : r = s := by simpa [gains,List.filterMap_cons,a] using mem
    subst r
    exact ⟨_,_,.here⟩
  | @next s raw j tail _ a _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,_,.here⟩
    have h' : r ∈ j :: gains k tail := by simpa [gains,List.filterMap_cons,a] using h
    obtain ⟨n,i,v⟩ := ih (p := p+1) (I := I+tiles k s) h'
    exact ⟨n,i,.later a v⟩

end Output

namespace History

def Paths (H : History k d) : Prop :=
  ∀ t, H.runs t ≠ [] → ∃ ts n, (Tree.plan (env k d t)).Path 0
    (Tree.program t (tasks k H.runs t.1)) (H.runs t) ts n .done

private theorem cancelled (full : (k.prog d).Complete H.runs) (empty : H.runs t = []) :
    ∃ u i, (k.prog d).Cancels H.runs u i t.1.val := by
  obtain ⟨z,run,end_⟩ := full t
  rw [empty] at run
  change z = (env k d t).start at run
  subst z
  rcases end_ with ex | cancel
  · change (env k d t).code[0]? = none at ex
    rw [H.setup.code t rfl] at ex
    cases ex
  change ∃ u i, (k.prog d).Cancels H.runs u i (k.clusters.clu t.1) at cancel
  rwa [H.setup.clu] at cancel

theorem active_lane (full : (k.prog d).Complete H.runs) (live : H.runs t ≠ [])
    (same : u.1 = t.1) : H.runs u ≠ [] := by
  intro empty
  obtain ⟨_,_,stolen⟩ := cancelled full empty
  rw [same] at stolen
  exact live ((H.issued.2.2.2.2 _ _ _ stolen).2 t (H.setup.clu _))

theorem Paths.cover (path : H.Paths) (full : (k.prog d).Complete H.runs)
    (exe : (k.prog d).Executes H.runs H.X) (A : CLC.Started H H.start) (hr : r < rows k) :
    ∃ c p I, H.runs (H.setup.scheduler c) ≠ [] ∧ Visit k c 0 0 (tasks k H.runs c) r p I := by
  have owns : ∃ c, H.runs (H.setup.scheduler c) ≠ [] ∧ r ∈ Output.route k H.runs c := by
    let c : Fin k.nctas := ⟨r,by rw [H.setup.nctas]; exact hr⟩
    by_cases h : H.runs (H.setup.scheduler c) = []
    · obtain ⟨t,i,raw,j,ask,ans⟩ := cancelled full h
      obtain ⟨a,ea⟩ := exe.own_event ask
      obtain ⟨_,req⟩ := A.clock.issued ea
      have live : H.runs t ≠ [] := by
        intro e
        simp [ownAt,e] at ask
      have h9 : wp t = 9 := by unfold wp; rw [req.hw]
      have h8 : ln t = 8 := by unfold ln; rw [req.hw]
      obtain ⟨_,_,tr⟩ := path t live
      have eq := H.setup.tasks_at_exit h9 h8 tr
      refine ⟨t.1,by rw [H.setup.scheduler_eq h9 h8]; exact live,
        List.mem_cons.mpr (.inr (Output.gained.mpr ⟨raw,?_,ans⟩))⟩
      rw [eq]
      exact List.mem_of_getElem? req.answer.1
    · exact ⟨c,h,.head _⟩
  obtain ⟨c,live,mem⟩ := owns
  obtain ⟨p,I,v⟩ := Output.visit (p := 0) (I := 0) (H.setup.tasks_jobs H.issued.2.2 c) mem
  exact ⟨c,p,I,live,v⟩

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.Paths.cover
