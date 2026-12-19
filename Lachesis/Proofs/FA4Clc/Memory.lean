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

/-- Each tile load lies in the producer's data rows, and the path observes its map register first, holding the generic
address of parameter 5, 6 or 7. -/
private theorem loads_observed : (decodeKernelText text).toOption.map (fun d =>
    (List.range d.body.length).all fun pc => match d.body[pc]? with
      | some (none,Instr.cpBulk (.sp .shared) (.sp .global) _ src (.tile _) (some _) none false) =>
        Paths.sites.contains pc && decide (400 ≤ pc ∧ pc < 700) && (Paths.registers pc).head? == some src &&
          [5,6,7].any fun i => (List.range 512).all fun t => [false,true].all fun b =>
            (Paths.terms t b pc).head? == some (.lit (paramGeneric+262144*(i+1)))
      | _ => true) = some true := by
  native_decide

include hd hc in
/-- The tile loads name the maps the launch places at parameters 5–7 (`Contract`'s `maps`), by the values the path
observes. -/
private theorem loads_placed {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream} {f : Profile ℓ runs}
    (H : Paths.ProfileOf tape win v f) : Routing.PlacedLoads tape := by
  intro t n dst src cs mb hit line
  have lt : t.2.val < 512 := by
    simpa [KLaunch.nthreads,block_of hd hc.admits,PTX.vol] using t.2.isLt
  have pcs := List.all_eq_true.mp (FA4.of_decode loads_observed hd) _
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp line).1)
  simp only [line,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,List.all_eq_true,
    List.mem_range,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at pcs
  obtain ⟨⟨⟨keep,lo,up⟩,reg⟩,i,hi,lit⟩ := pcs
  rw [← H.pc hit] at line keep reg lit lo up
  have active : (Paths.values (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t) (f.pos t n)).isSome := by
    revert lo up
    rcases f.pos t n with ⟨_|o,z,pc⟩ <;> intro lo up <;> dsimp only at lo up <;>
      simp [Paths.values,Paths.data,show ¬874 ≤ pc by omega,show ¬3400 ≤ pc by omega] <;> omega
  have h := H.details (w := Work.ofStream (ℓ := ℓ) t.1 (v t.1)) rfl rfl hit rfl (H.entered hit keep) line active
  have first : (Paths.terms t.2 ((f.pos t n).inner == 1) (f.pos t n).pc).head? =
      some (.lit (paramGeneric+262144*(i+1))) := by
    cases (f.pos t n).inner == 1
    exacts [(lit _ lt).1,(lit _ lt).2]
  obtain ⟨rs,hr⟩ := List.head?_eq_some_iff.mp reg
  obtain ⟨ts,ht⟩ := List.head?_eq_some_iff.mp first
  rw [hr,Paths.readings,ht] at h
  simp only [List.map_cons,Term.eval] at h
  rw [mapM_head] at h
  have param : (paramLayout.map Prod.fst)[i]? = some (262144*(i+1)) := by rcases hi with rfl|rfl|rfl <;> rfl
  obtain ⟨m,hm,-⟩ := hc.maps i (by rcases hi with rfl|rfl|rfl <;> decide)
  rw [Option.mem_def,mapAt_eq hd,param] at hm
  rw [TState.num_of_val h.1]
  exact Option.isSome_iff_exists.mpr ⟨m,hm⟩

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
    Routing.protocol path hd block hc.cluster checked hr he ha inj hn live (loads_placed hd hc H) H.wins H.pc
      (fun mem => H.prior (Paths.listed_sync mem)) (H.used hd block) rfl
  have matrix (c : Fin ℓ.nctas) : Matrix.Execution (w c) f tape G :=
    Matrix.execution hd hc checked hr he ha live H common rfl (flow c)
  refine ⟨f,win,v,⟨tr,?_,?_⟩,H,?_⟩
  · intro c
    exact Stats.Execution.ofPaths H rfl
      (Input.Execution.ofPaths hd block checked H rfl (matrix c) (flow c))
  · intro c
    exact (Output.chart (w := w c) H block rfl).context (matrix c) (flow c) hd block hc.cluster checked hr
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
  have A := admitted hd block hc.cluster hc.maps hc.admits hr tape he checked walk ha inj hn
  have R := A.resources hd block hc.cluster hc.admits hc.smem checked hr he ha nc prefer
  obtain ⟨f,win,v,T,H,index,hist⟩ := A.transfers hd hc hr he ha checked walk inj hn
    (fun t => R.clean (tape t).last_run) prefer
  exact ⟨g,name,tape,f,win,v,index,checked,walk,inj,hn,A,R,T,H,hist⟩

theorem prefixes :
    (∀ t, (runs t).length ≤ bound ℓ d) ∧ ¬G.Wrong ∧ ((ℓ.prog d).Complete runs → ¬G.Faulty) := by
  obtain ⟨g,name,tape,f,win,v,_,checked,walk,inj,hn,A,R,T,H,-⟩ := observations hd hc hr he ha
  have block := block_of hd hc.admits
  have nc := checked.ready.coherent hr he
  have cells := Matrix.cells (v := v) hd checked block hc.cluster checked.ready.supports hr he ha A.delivery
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
