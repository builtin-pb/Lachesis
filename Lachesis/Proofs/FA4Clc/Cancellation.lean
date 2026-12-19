import Proofs.FA4Clc.Confined
import Proofs.FA4Clc.Bootstrap
import Proofs.Kit.Barriers.Dispatch.Agreement
import Proofs.Kit.Barriers.Dispatch.Lifetime
import Proofs.Kit.Barriers.Description

/-!
# Cancellation safety on the causal program

Recover the actual stream before directing any branch on a response.
The independently validated addresses exclude unrelated traffic at
the two counters and the response. No premises on their contents.
-/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Front Exec.Protocol Prog

private theorem returns : Chart.Returns description.crew (.mb 2344) := by
  intro p hw d u send k i hi
  change i < 32 at hi
  have role : (32*p.role+i)/32 = p.role := by omega
  simp [Crew.localPulses,description,crew,lane,project,role,hw,send,seatCount,wide,mode,Mode.slots]

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

structure Facts (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) : Prop where
  allowed : ¬G.RetryCancel
  seeds : Initializers (ℓ := ℓ) G "__dynamic_shmem__0" mode
  words : Guarded (ℓ := ℓ) G "__dynamic_shmem__0" counters cues.keep
  bytes : ∀ (j : Fin ℓ.nctas) l, l ∈ Mailbox.span "__dynamic_shmem__0" j 2352 16 →
    ∀ done, G.Protected l done
  lifetime : (ℓ.prog d).Executes runs G →
    (∀ t, (ℓ.prog d).Started runs ((ℓ.prog d).clu ((ℓ.prog d).cta t)) →
      Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) →
    ∀ {e l}, G.CancelIn e l → G.InLifetime (G.home l) e
  reads : ∃ win : Nat → Nat → Fin 32, ∃ index,
    Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val) ∧ Mailbox.Responses G tape
    (fun t => (description.crew.memberAt (ℓ := ℓ) win t).inp) (.mb 2336) index

variable (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
  (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
  (hr : (ℓ.prog d).Runs runs) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))

include hd block single maps hr

set_option maxHeartbeats 1000000 in
private theorem answers (events : (ℓ.prog d).Issued runs G) (ha : G.Admitted) (nc : ∀ e, ¬G.IsNc e) :
    Facts G tape := by
  obtain ⟨B,name,inj,units,hn⟩ := events
  obtain ⟨_,checked,_⟩ := identified hd
  obtain ⟨reserve,only⟩ := checked.confined (spaces hd) block single hr tape hn
  obtain ⟨g,a,h,ready,free,_,tests,links,area⟩ := initial hd block single maps hr B ha inj hn
    (fun j b hb => reserve j b (List.mem_append_right _ hb))
  obtain ⟨win,el⟩ := Warp.live_winners hr
  obtain ⟨scans,f,tr,selected,seeds,guard,rules⟩ := area win tape el
  let u : Mailbox.Channel ℓ d runs G :=
    { Q := Cut, R := Option Bool, kernel := description, stop := .exit, region := "__dynamic_shmem__0"
      block := h, box := response, empty := .mb 2344, sender := 14, schedule := a
      kept := cues.keep, win := win, tape := tape, name := name, report := f, script := tr
      selectedRun := selected, scans := scans, tests := tests, origins := fun _ => rfl
      aligned := rfl, keptFull := rfl, mode := by rw [free.mode,ready.mode]; rfl
      returns := returns, elected := fun _ _ _ => rfl, cycle := links, inj := inj, named := hn }
  have H : u.Actual := ⟨B,units,ha,rules⟩
  rw [free.mode,ready.mode] at seeds
  exact ⟨H.no_retry only nc hr.2.2,seeds,guard,fun j _ hl _ => H.protected only nc (j := j) hl,
    H.lifetime,win,u.index,el,H.responses only nc hr.2.2⟩

variable (he : (ℓ.prog d).Executes runs G)
include he

theorem no_retry (ha : G.Admitted) :
    Facts G tape := by
  obtain ⟨_,checked,_⟩ := identified hd
  exact answers hd block single maps hr tape he.issued ha (checked.ready.coherent hr he)

theorem stalled {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
    (hang : G.HangAt D) (hp : G.RestrictsTo D H) (ha : H.Admitted) :
    Facts H tape := by
  obtain ⟨_,checked,_⟩ := identified hd
  apply answers hd block single maps hr tape (he.issuedAt hang hp) ha _
  rintro e ⟨_,_,_,_,_,ev⟩
  exact checked.ready.coherent hr he e.val ⟨_,_,_,_,_,hp.own_iff.mp ev⟩

#print axioms no_retry
#print axioms stalled
end Lachesis.FA4Clc.Proof
