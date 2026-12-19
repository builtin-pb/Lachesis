import Proofs.FA4Clc.Causal
import Proofs.Kit.Barriers.Trace.Phases
import Proofs.Kit.Barriers.Program.Cuts

/-!
# Entry, dispatch and return of the causal program on actual runs

Use the contract's block and maps fields and separation of the
two counter words. No trip counts or agreement of branch outcomes.
The conclusion concerns these counters, including their initial
values. The payload still needs the order and byte argument.
-/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Front Exec.Protocol Prog

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}

set_option maxHeartbeats 800000 in
theorem initial (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (ha : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (reserve : ∀ (j : Fin ℓ.nctas) b, b ∈ counters → Reserved G (LocalWord.fp "__dynamic_shmem__0" j (.mb b))) :
    ∃ g a, ∃ h : Blocks description d ℓ "__dynamic_shmem__0" .exit,
      description.Evidence d g ∧ cues.Free description d g a ∧ ExpectSkippable g ∧ Mailbox.tests d.body ∧
      Recycle a (.mb 2336) (.mb 2344) 14 16 ∧
      ∀ (win : Nat → Nat → Fin 32) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)),
        Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val) →
        (∀ t, response.Scanned 1024 (tape t)) ∧
        ∃ f tr, h.Selected a cues.keep win tape G name (fun t => (runs t).length) f tr ∧
          Initializers (ℓ := ℓ) G "__dynamic_shmem__0" a.mode ∧
          Guarded (ℓ := ℓ) G "__dynamic_shmem__0" counters cues.keep ∧
          ∀ j : Fin ℓ.nctas,
            let marks t := (f.marks t).filter (selected cues.keep ∘ Prod.snd)
            let chart := f.chart marks name (h.thread j) (Blocks.wins (ℓ := ℓ) win j)
            let code := (tr j).trace.map Stamp.toPacket
            ((chart.layout description.crew code G).plan a.mode (tr j).trace).Rules G := by
  obtain ⟨g,⟨ready,_,addresses,after,launch,_⟩,_,a,free,entry,skippable,area,links⟩ := identified hd
  refine ⟨g,a,launch ℓ block single,ready,free,skippable,area.tests,links,?_⟩
  intro win tape el
  refine ⟨fun t => area.atLane (t := t) (launch ℓ block single) hr tape el
    (w := t.2.val%32 == (win t.1 (t.2.val/32)).val) rfl,?_⟩
  obtain ⟨f,tr,account⟩ := (launch ℓ block single).independent (tape := tape) ready free hr el B ha inj hn
    (Includes.full G name) (fun _ => le_rfl) (credited addresses maps win)
  have known := account.whole B inj hn entry
  exact ⟨f,tr,account,known.seeds,account.protect known hr B ha inj hn entry reserve (ready.fenced (launch ℓ block single).unpaired after hr B 0),fun j =>
    (account.projects known hr B ha inj hn entry reserve (ready.fenced (launch ℓ block single).unpaired after hr B 0) j).rules
      (tr j).checked ha⟩

#print axioms initial
end Lachesis.FA4Clc.Proof
