import Proofs.FA4Clc.Access
import Proofs.FA4Clc.Input.FromPaths
import Proofs.FA4Clc.Matrix.FromPaths
import Proofs.FA4Clc.Output.FromPaths
import Proofs.FA4Clc.Stats.FromPaths
import Proofs.Kit.Cut

/-!
# Memory safety through cancellation

Fix the thread runs and one admitted execution. Each started CTA has
its own sequence of tiles. Read all transfers and waits from the same
sequence, so a phase used to justify a copy is also the phase used by
the matrix instruction that consumes it. A complete run additionally
owes the last response and the return of the allocator's resources.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)

include hd hc hr he ha

private theorem Account.transfers (A : Account g G name tape (fun t => (runs t).length))
    (checked : Checked d g) (walk : steering d g)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    ∃ f win v, Transfers G f tape win v ∧ Paths.ProfileOf tape win v f ∧
      ∃ index, ∀ c, Mailbox.History G index c (v c) := by
  have block := block_of hd hc.admits
  obtain ⟨h,win,v,path⟩ := A.plan
  obtain ⟨f,H⟩ := Paths.profile hd block hc.admits hr he ha A path walk live prefer
  obtain ⟨_,cert⟩ := Out.certificate hd
  have tr := Out.trace hd hc.admits block hc cert checked hr he ha live path
  have common := peers hd h.aligned hc.admits hr he.upTo ha A.facts A.loads (fun _ => le_rfl)
  let w (c : Fin ℓ.nctas) := Work.ofStream (ℓ := ℓ) c (v c)
  have flow (c : Fin ℓ.nctas) : Routing.Handoffs f (Routing.Site (w c) f) G :=
    Routing.protocol path hd block checked hr he ha inj hn live H.wins H.pc
      (fun mem => H.prior (Paths.listed_sync mem)) (H.used hd block) rfl
  have matrix (c : Fin ℓ.nctas) : Matrix.Execution (w c) f tape G :=
    Matrix.execution hd hc checked hr he ha live H common rfl (flow c)
  refine ⟨f,win,v,⟨tr,?_,?_⟩,H,?_⟩
  · intro c
    exact Stats.Execution.ofPaths H rfl
      (Input.Execution.ofPaths hd block checked H rfl (matrix c) (flow c))
  · intro c
    exact (Output.chart (w := w c) H block rfl).context (matrix c) (flow c) hd block checked hr
  obtain ⟨index,_,_,_,hist,_⟩ := path
  exact ⟨index,hist⟩

/-- Use the same dynamic observations for the safety and output proofs.
In particular the index on a successful cancellation identifies the
tile processed next by the issuing CTA. -/
theorem observations :
    ∃ g name, ∃ (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (f : Profile ℓ runs), ∃ win v index,
      Checked d g ∧ steering d g ∧
      Function.Injective name ∧
      (∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) ∧
      Account g G name tape (fun t => (runs t).length) ∧ Resources d ℓ runs G ∧
      Transfers G f tape win v ∧ Paths.ProfileOf tape win v f ∧
      ∀ c, Mailbox.History G index c (v c) := by
  classical
  obtain ⟨g,checked,walk,_⟩ := identified hd
  have block := block_of hd hc.admits
  have nc := checked.ready.coherent hr he
  choose tape prefer using fun t => prefer_exit (hr.1 t)
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  have A := admitted hd block hc.maps hc.admits hr tape he checked walk ha inj hn
  have R := A.resources hd block hc.admits hc.smem checked hr he ha nc prefer
  obtain ⟨f,win,v,T,H,index,hist⟩ := A.transfers hd hc hr he ha checked walk inj hn
    (fun t => R.clean (tape t).last_run) prefer
  exact ⟨g,name,tape,f,win,v,index,checked,walk,inj,hn,A,R,T,H,hist⟩

theorem prefixes :
    (∀ t, (runs t).length ≤ bound ℓ d) ∧ ¬G.Wrong ∧ ((ℓ.prog d).Complete runs → ¬G.Faulty) := by
  obtain ⟨g,name,tape,f,win,v,_,checked,walk,inj,hn,A,R,T,H,-⟩ := observations hd hc hr he ha
  have block := block_of hd hc.admits
  have nc := checked.ready.coherent hr he
  have cells := Matrix.cells (v := v) hd checked block checked.ready.supports hr he ha A.delivery
    (fun c => (T.stats c).input.matrix)
  have protect {e l} (ni : ¬G.IsInit e) (mem : G.IsMemOp e) (hit : G.In e l) :
      G.Protected l ((ℓ.prog d).Complete runs) := by
    by_cases ctrl : control ℓ l
    · exact A.protected ni mem hit ctrl _
    by_cases wg : groupStorage l
    · exact R.protect wg
    by_cases param : d.V.spaceOf l = .param
    · obtain ⟨_,ok⟩ := prepared walk
      exact checked.ready.arguments (single_of hd).2 hc.admits ok.names ok.clean hr he ha param
    by_cases cell : ∃ c row col, l = .cell c row col
    · obtain ⟨_,_,_,rfl⟩ := cell
      exact (cells _ _ _).1
    exact T.protected hd hc checked hr he ha inj (T.classify hd hc checked hr he inj hn A)
      ⟨ctrl,wg,param,fun c row col eq => cell ⟨c,row,col,eq⟩⟩ ni mem hit
  have lifetime (done : (ℓ.prog d).Complete runs) :
      ∀ {e l}, G.CancelIn e l → G.InLifetime (G.home l) e :=
    A.facts.lifetime he (fun t started => H.prefer t (done.active_exit hr.2.2 started))
  obtain ⟨order,fed,valid,finish⟩ := he.checked_of_lifetime ha (ℓ.initial_clear d) nc lifetime
    (fun hf {_} => checked.ready.empty hr he ha (single_of hd).2 hf) protect
  have ok : ¬G.Wrong := by
    rintro (race|⟨r,obj,w,l,rf,left⟩|phase|fault|⟨i,_,bad,_⟩|retry)
    · exact order race
    · obtain ⟨_,val⟩ := fed.source ha obj (nc r) rf
      rw [val] at left
      cases left
    · exact A.placement.no_window ha he.upTo.finite_noninitial phase
    · exact valid fault
    · exact nc i bad
    exact A.facts.allowed retry
  exact ⟨A.length,ok,fun done bad => bad.elim ok (fun h => h.elim (finish done).1 (finish done).2)⟩

#print axioms prefixes
end Lachesis.FA4Clc.Proof
