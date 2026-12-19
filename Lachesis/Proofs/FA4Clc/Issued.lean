import Proofs.FA4Clc.Failures
import Proofs.FA4Clc.Write.Step
import Proofs.FA4Clc.Steer.Accepted
import Proofs.Kit.Barriers.Dispatch.Sender
import Proofs.Kit.Warp.Retry

/-! # Ordinary progress in the presence of later issued records

A fault at a meeting can be compared with its peers through the same
number of responses. At a live instruction the output address depends
only on that lane's earlier responses. In either case, failure requires
a deallocation. This rules out failure before the first response or in
the sender warp, as needed to justify those very responses.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox

variable {ℓ : KLaunch} {d : KDecoded}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (hr : (ℓ.prog d).Runs runs)
  (sub : ∀ u, runs u <+: issued u)
  (hl : ∀ u, Later ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (issued u))
  (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)
include hd hc hr sub hl he adm

private theorem output {win : Nat → Nat → Fin 32}
    (el : Warp.Elections ℓ d runs (Out.choice (ℓ := ℓ) win))
    {t} (pay : Nat → Nat) (inside : ∀ n, (pay n).testBit clcSuccess → Inside ℓ.grid (position (pay n)))
    (read : ∀ {i}, i < (runs t).length →
      ReplyAt (tape t) (description.crew.memberAt (ℓ := ℓ) win t).inp (.mb response.full) pay i)
    (live : ((tape t).st (runs t).length).fault = false)
    (stuck : NoStep ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    ∃ g a n, d.body[((tape t).st (runs t).length).pc]? = some (g,.dealloc a n) := by
  by_contra no
  obtain ⟨_,checked,walk,_⟩ := identified hd
  have next := next_of_output hd hc hr (tape t).last_run live
    (fun ⟨g,a,n,hit,_⟩ => no ⟨g,a,n,hit⟩)
    (Out.progress_prefix (tape := tape) (t := t) (win := win) hd hc hc.admits hc.smem
      checked (block_of hd hc.admits) walk hc.maps hr sub he hl adm live el pay read inside)
  obtain ⟨r,s,h⟩ := next.resolve_left stuck.1
  exact stuck.2 r s h

set_option maxHeartbeats 1200000 in
theorem issued_agreement
    (met : (ℓ.prog d).Met issued) (hs : (ℓ.prog d).Scheduled issued)
    (tail : ∀ t, ∃ ys, issued t = runs t ++ ys ∧
      Later ((ℓ.prog d).env t) ((tape t).st (runs t).length) ys)
    (blocked : ∀ t, runs t ≠ issued t → Warp.Interrupted tape t) :
    Warp.Common (masks d) tape (fun t => (runs t).length) ∧
    (∀ t, ((tape t).st (runs t).length).fault = false →
      NoStep ((ℓ.prog d).env t) ((tape t).st (runs t).length) →
      ∃ g a n, d.body[((tape t).st (runs t).length).pc]? = some (g,.dealloc a n)) ∧
    (∀ t i, i ≤ (runs t).length → ∀ g a n,
      d.body[((tape t).st i).pc]? = some (g,.dealloc a n) →
      ∀ y : State, y.pc = ((tape t).st i).pc+1 → y.fault = false → y.regs = ((tape t).st i).regs →
        ∀ rs, Later ((ℓ.prog d).env t) y rs → ∀ r ∈ rs, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩) := by
  classical
  obtain ⟨g,checked,walk,_,_,_,_,area,_⟩ := identified hd
  obtain ⟨_,ready⟩ := prepared walk
  have block := block_of hd hc.admits
  have B := checked.blocks ℓ block hc.cluster
  have hw : ℓ.nthreads % 32 = 0 := by rw [B.threads]; omega
  obtain ⟨win,el⟩ := Warp.live_winners hr
  let inp := fun t => (description.crew.memberAt (ℓ := ℓ) win t).inp
  have scans (t) : response.Scanned (inp t).base (tape t) :=
    area.atLane (t := t) B hr tape el (w := Out.choice (ℓ := ℓ) win t) rfl
  have verified : mailbox d := (Bool.and_eq_true_iff.mp (FA4.of_decode checkedSlot hd)).2
  unfold mailbox at verified
  have low : Out.storage.base ≤ (monitor d).band.first := by dsimp only [Monitor.band,monitor]; decide
  have data (t) : Nonempty (Monitor.Traced (monitor d) Out.storage.name Out.storage.base
      (Out.choice (ℓ := ℓ) win t) (tape t)) := by
    refine Monitor.traced (t := t) (tape := tape) verified checked.ready B hr el low
      ?_ (Out.storage_eq hd hc.cluster hc.smem).1 ?_ ?_ ?_ ?_
    all_goals dsimp only [monitor]; decide
  let paths := fun t => Classical.choice (data t)
  have check := FA4.of_decode checkedMasks hd
  have full (t) : (monitor d).full = (inp t).base + response.full := rfl
  have src (t) : (inp t).source = requestSources (.mb response.full) _ := rfl

  have cut (t) (ne : runs t ≠ issued t) :
      ∃ g i, d.body[((tape t).st (runs t).length).pc]? = some (g,i) ∧
        g.eval ((ℓ.prog d).env t) ((tape t).st (runs t).length) = some true ∧ (monitor d).boundary i := by
    rcases blocked t ne with no | ⟨r,z,o,ins,hv,meet,_⟩
    · cases hf : ((tape t).st (runs t).length).fault with
      | false =>
        rcases failed_line hd hc hr (tape t).last_run hf no with
          ⟨g,a,n,line,on⟩ | ⟨g,i,line,on,output⟩
        · exact ⟨_,_,line,on,by simp [Monitor.boundary]⟩
        exact ⟨_,_,line,on,by simp [Monitor.boundary,show (monitor d).output i = true from output]⟩
      | true =>
        obtain ⟨g,i,line,mask,on⟩ := ((paths t).early.place _ le_rfl).2.2 hf
        exact ⟨g,i,line,on,by simp [Monitor.boundary,mask]⟩
    obtain ⟨_,g,i,line,facts⟩ := Warp.stepFacts hv
    obtain ⟨mask,on,_⟩ := facts.meet _ _ _ meet
    exact ⟨g,i,line,on,by simp [Monitor.boundary,mask]⟩
  have separate : (monitor d).full ≠ (monitor d).empty ∧
      (monitor d).full+8 ≤ (monitor d).box ∧ (monitor d).empty+8 ≤ (monitor d).box := by
    dsimp only [monitor]; decide
  have width : (monitor d).lanes = ℓ.nthreads := by rw [B.threads]; rfl
  have tests := Monitor.replies (m := monitor d) (tape := tape) (box := response) (win := win)
    B (base := Out.storage.base) (input := inp) (by dsimp only [monitor]; decide)
    full src (fun _ => rfl) low separate (by dsimp only [monitor]; decide) width paths scans he hs adm tail cut
  obtain ⟨pay,inside,read⟩ := tests (by
    intro M pay inside read t ne small
    obtain ⟨stop,le,limited,ends⟩ := stops tape inp response.full M
    have ev := prefix_evidence (tape := tape) (input := inp) (w := response.full) (pay := pay)
      (fun {u i} lt => read (lt.trans_le (le u))
        ((observations_mono tape inp _ u lt.le).trans (limited u)))
      le (fun _ _ => rfl) (fun _ _ => rfl) check B.unpaired hc.admits ready.names ready.clean sub hl he adm
    obtain ⟨u,role,i,hi,bound,g,a,n,line⟩ := failed_before hr ev B.aligned check
      (fun _ _ => rfl) (fun _ _ => rfl) ends B.unpaired hw sub hl met he adm limited
      (fun v bound => output (tape := tape) (t := v) (win := win) hd hc hr sub hl he adm el
        (pay v.1) (inside v.1)
        (fun {i} lt => read lt ((observations_mono tape inp _ v lt.le).trans bound)))
      small (blocked t ne)
    obtain ⟨seen,other,_⟩ := (paths u).retire separate.1 (full u) (src u) hi line
    exact ⟨seen.trans_le bound,fun same => other (role.symm.trans same)⟩)
  have ev := prefix_evidence (tape := tape) (input := inp) (w := response.full) (pay := pay)
    (stop := fun t => (runs t).length) read (fun _ => le_rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    check B.unpaired hc.admits ready.names ready.clean sub hl he adm
  exact ⟨ev.common hr.2.1 B.aligned,
    fun t => output (tape := tape) (t := t) (win := win) hd hc hr sub hl he adm el
      (pay t.1) (inside t.1) (fun lt => read lt),
    fun t i hi _ _ _ line => ((paths t).retire separate.1 (full t) (src t) hi line).2.2⟩

#print axioms issued_agreement

omit hr sub hl he adm in
theorem ordinary : (ℓ.prog d).Undefined → (ℓ.prog d).OrdinaryFailure := by
  have cover := (Bool.and_eq_true_iff.mp (FA4.of_decode checkedMasks hd)).1
  have hw : ℓ.nthreads % 32 = 0 := by simp [KLaunch.nthreads,block_of hd hc.admits,PTX.vol]
  refine Warp.ordinary_of_dealloc (C := masks d) (single_of hd).2 hw (regular_meeting cover noMask) ?_
  intro runs issued E G tape hr sub later hx ha hm hs tail blocked
  obtain ⟨common,progress,retire⟩ :=
    issued_agreement (tape := tape) hd hc hr sub later hx ha hm hs tail blocked
  exact ⟨progress,fun v i hi _ => retire v i hi,
    fun h h' => common.same hr cover noMask h h' (Warp.visit h).length (Warp.visit h').length⟩

#print axioms ordinary
end Lachesis.FA4Clc.Proof
