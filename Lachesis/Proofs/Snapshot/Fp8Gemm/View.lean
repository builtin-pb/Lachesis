import Proofs.Snapshot.Fp8Gemm.Cluster
import Proofs.Snapshot.Fp8Gemm.Scheduler.Boot
import Proofs.Snapshot.Shared.Project.Units
import Proofs.Snapshot.Shared.Project.Broadcast

/-!
# Issued execution or admitted part of a stall

Record positions are chosen on the original runs. Event membership is
read in the admitted execution, which can be a strict restriction.
-/
namespace Lachesis.Gemm
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor}

structure View (h : Host ℓ program a b c)
    (runs : Thread ℓ → List (StepOut Loc)) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) where
  name : E → Name (Thread ℓ) Loc
  index : Index (ℓ.prog program) runs G name
  units : Units runs name
  run : ∀ t, Trace ((ℓ.prog program).env t) (runs t)
  start : ∀ t, (run t).st 0 = ((ℓ.prog program).env t).start
  entry : Thread ℓ → Nat
  book : Thread ℓ → Journal
  log : ∀ t : Thread ℓ, Job.Roster (ℓ := ℓ) (u := t.1) (t := t.2) (run t) (entry t) (book t)
  met : (ℓ.prog program).Met runs
  issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t)
  support : Support run
  admitted : G.Admitted

namespace View
variable (h : Host ℓ program a b c)

theorem build {name} (index : Index (ℓ.prog program) runs G name) (units : Units runs name)
    (ad : G.Admitted) (met : (ℓ.prog program).Met runs)
    (issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t))
    (w : ∀ t, Trace ((ℓ.prog program).env t) (runs t))
    (s : ∀ t, (w t).st 0 = ((ℓ.prog program).env t).start)
    (support : Support w)
    (agree : ∀ t : Thread ℓ, Broadcast (ℓ := ℓ) (u := t.1) (t := t.2) (w t)) :
    ∃ v : View h runs G, v.name = name ∧ v.run = w := by
  choose entry book log using fun t : Thread ℓ => Job.roster h (u := t.1) (t := t.2) (w t) (s t) (agree t)
  exact ⟨⟨name,index,units,w,s,entry,book,log,met,issued,support,ad⟩,rfl,rfl⟩

theorem full (events : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) (met : (ℓ.prog program).Met runs)
    (issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t)) :
    ∃ v : View h runs G, Total (ℓ.prog program) runs v.name := by
  obtain ⟨name,index,cov⟩ := Index.full events
  have all := issued
  choose z hz using all
  choose w s using fun t => trace_of_run (e := (ℓ.prog program).env t) (hz t)
  have agree (t) := issued_broadcast h issued met (t := t) (w t) (s t).1 events ad
  obtain ⟨v,rfl,_⟩ := build h index cov.units ad met issued w (fun t => (s t).1) (.inl ⟨_,G,events,ad⟩) agree
  exact ⟨v,cov⟩

theorem actual {name} (index : Index (ℓ.prog program) runs G name) (units : Units runs name)
    (ad : G.Admitted)
    (hr : (ℓ.prog program).Runs runs)
    (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)) :
    ∃ v : View h runs G, v.name = name ∧ ∀ t, (v.run t).st = (tape t).st := by
  let w (t) : Trace ((ℓ.prog program).env t) (runs t) :=
    ⟨(tape t).st,fun _ _ row => .inl ((tape t).step row)⟩
  obtain ⟨v,names,eq⟩ := build h index units ad hr.2.1 hr.later w (fun t => (tape t).start)
    (.inr fun t _ lt => (tape t).fault_free lt)
    (fun t => run_broadcast h hr (tape t))
  exact ⟨v,names,fun t => by rw [eq]⟩

variable {h} (v : View h runs G)

theorem lane (u : Fin ℓ.nctas) (hx : x ∈ readers) :
    (v.book (place h u x)).Receives (v.run (place h u x)) x.1.1 := by
  have yes := (v.log (place h u x)).lane (by rw [place_job]; exact reader_iff.mp hx)
  rwa [place_rank] at yes

theorem schedule (u : Fin ℓ.nctas) (l : Fin 32) :
    let t := place h u (manager l)
    let w := v.book t
    Schedule (v.run t) (v.entry t) l w.last w.raw ∧
    w = Journal.controller (v.entry t) l w.last w.raw := by
  have sched := (v.log (place h u (manager l))).scheduler (by rw [place_job]; rfl)
  rw [place_lane] at sched
  exact sched

end View
end Lachesis.Gemm
