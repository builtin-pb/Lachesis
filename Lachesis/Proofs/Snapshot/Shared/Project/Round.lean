import Proofs.Snapshot.Shared.Project.Attendance
import Proofs.Snapshot.Shared.Project.Join

/-! # A cluster wait first waits on its warp, then on the cluster -/
namespace Lachesis.Project.Stall
open Flow Warp Front

variable {ℓ : KLaunch} {d : KDecoded} (c : Stall (ℓ.prog d))
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat}

theorem round (admits : ℓ.Admits d) (hw : ℓ.nthreads % 32 = 0)
    (p : c.Waiting t i) (site : d.body[((c.tape t).st i).pc]? = some (none,.cluWait))
    (paid : ∀ s : Fin ℓ.nctas × Fin ℓ.nthreads,
      ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 →
        ∃ a, c.D a ∧ c.X.Arrival (((ℓ.prog d).env t).round (((c.tape t).st i).clu/2)) a ∧
          c.X.thOf a = some s) : c.Joining t i := by
  let E := (ℓ.prog d).env t
  let s := (c.tape t).st i
  have row := List.getElem?_eq_getElem (c.record p)
  have hv := (c.tape t).step row
  obtain ⟨b,k,j,a,pause,pos,part,test⟩ := c.access p
  have event := Prog.ev_own c.index.atName pos part
  rw [ownAt,row,Option.bind_some] at part
  rw [Valid,show E.code[s.pc]? = some (none,.cluWait) from site] at hv
  rcases post_of_step hv with ⟨_,⟨mt,v⟩,act⟩|⟨_,quiet,_⟩
  swap; · simp [quiet] at part
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at act
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := act
  split at h
  swap
  · have bad := c.blocks p row
    rw [← (Prod.mk.inj h).1] at bad
    simp [Blocks,meetEv] at bad
  have shape := (Prod.mk.inj h).1
  rw [← shape] at part
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at part <;>
    subst a <;> try contradiction
  · have has : ownAt c.runs t i 0 1 = some (.acc ⟨[E.meet s.meets],
        .rmw .weak .rendezvousArrive none mt.2.1⟩) := by
      rw [ownAt,row,← shape]; rfl
    obtain ⟨u,hu,_⟩ := c.prior pause pos (.inr ⟨rfl,by decide⟩) has
    rw [peers hw] at event
    exact ⟨⟨u.1,_,0,_,_,u.2,by decide,Prog.ev_own c.index.atName hu has⟩,b,1,_,_,pause,event⟩
  exact (c.cluster admits paid pause event).elim

end Lachesis.Project.Stall
