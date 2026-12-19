import Proofs.Kit.Barriers.Visits.Boundary
import Proofs.FA4Clc.Steer.Peers
import Proofs.FA4Clc.Steer.Permitted
import Proofs.FA4Clc.Steer.Supply
import Proofs.FA4Clc.Steer.Resources
import Proofs.Kit.Barriers.Wait.Progress
import Proofs.Kit.Barriers.Access.Data
import Proofs.Kit.Barriers.Access.Arguments
import Proofs.FA4Clc.Steer.Local
import Proofs.FA4Clc.Steer.Products
import Proofs.FA4Clc.Steer.Tiles

/-!
# Warp progress and the running allocator

Use the response stream both to recover the warp's branch choices
and to find an enabled wait in any putative stall.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}

def control (ℓ : KLaunch) (l : Loc) :=
  ∃ j : Fin ℓ.nctas, l ∈ span "__dynamic_shmem__0" j 2352 16 ∨
    ∃ w, l ∈ LocalWord.fp "__dynamic_shmem__0" j w ∧ (∀ b, w = .mb b → b ∈ shared)

theorem Account.protected (a : Account g G name tape stop) {e l}
    (ni : ¬G.IsInit e) (mem : G.IsMemOp e) (hit : G.In e l)
    (hl : control ℓ l) (done : Prop) : G.Protected l done := by
  obtain ⟨j,response|⟨w,byte,inits⟩⟩ := hl
  · exact a.facts.bytes j l response done
  exact a.guarded j w rfl inits ni mem hit byte

variable {D : E → Prop}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}

theorem Account.resources (A : Account g G name tape (fun t => (runs t).length))
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (ha : ℓ.Admits d) (smem : 232448 ≤ ℓ.dyn) (checked : Checked d g)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (nc : ∀ e, ¬G.IsNc e)
    (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) : Resources d ℓ runs G := by
  have B := checked.blocks ℓ block single
  have same := peers hd B.aligned ha hr he.upTo adm A.facts A.loads (fun _ => le_rfl)
  obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp (FA4.of_decode checkedMasks hd)
  obtain ⟨slot,_⟩ := Bool.and_eq_true_iff.mp (FA4.of_decode checkedSlot hd)
  exact checked.resources slot (FA4.of_decode registerSites hd) block single smem hr he adm nc
    ok noMask same A.delivery prefer

#print axioms Account.resources

/-- Use one and the same itinerary for all warp and phase obligations. -/
theorem answer (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (ha : ℓ.Admits d) (checked : Checked d g) (extra : ExpectSkippable g)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G)
    (hang : G.HangAt D) (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (inj : Function.Injective name)
    (onto : ∀ x, ((ℓ.prog d).evAt runs x).isSome → ∃ a, name a = x)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (ex : ∀ t, (∀ u i, ¬(ℓ.prog d).Cancels runs u i ((ℓ.prog d).clu ((ℓ.prog d).cta t))) →
      (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length))
    (A : Account g H (name ∘ Subtype.val) tape stop)
    (ends : Ends G D runs stop) :
    ∃ b, G.WaitsAt D b ∧ G.AnswersLast H b := by
  obtain ⟨h,win,v,path⟩ := A.plan
  obtain ⟨_,_,_,_,_,follows,account⟩ := id path
  have reserved := (checked.confined (spaces hd) block single hr tape (Report.restriction hp hn)).1
  have seeds : Initializers (ℓ := ℓ) H "__dynamic_shmem__0" g.mode := by
    rw [checked.ready.mode]
    exact A.facts.seeds
  have synced := peers hd h.aligned ha hr (Exec.Protocol.Prefix.stall he hang hp).events adm
    A.facts A.loads follows.stop
  have aligned : Aligned G D (masks d) tape stop := ⟨h.unpaired,hr,he,hang,synced,ends,ex⟩
  obtain ⟨passes,loops⟩ := Bool.and_eq_true_iff.mp (FA4.of_decode checkedMasks hd)
  have meetings_ok : Meetings (masks d) d := meetings passes noMask
  obtain ⟨plain,policy⟩ := Bool.and_eq_true_iff.mp (FA4.of_decode permitted hd)
  have unfenced : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body := fun _ _ _ hm => by
    simpa using List.all_eq_true.mp (FA4.of_decode (f := fun d => d.body.all fun x => !x.2 matches .cpFenceProxy ..)
      (a := true) (by native_decide) hd) _ hm
  have step := aligned.localProgress plain unfenced meetings_ok (waitGuards meetings_ok loops) hp adm
    (Report.restriction hp hn) checked.ready checked.opening align
    (permissions.certified policy) (input_mem win) (excludes extra) account
  exact account.answer ends (fun _ _ => ⟨seeds,CutReads.stall he hang hp ends⟩)
    checked.ready checked.opening hr he hang hp adm inj onto hn ex reserved
    (checked.ready.fenced (checked.blocks ℓ block single).unpaired checked.after hr (.stall he hang hp) 0) step

#print axioms answer
end Lachesis.FA4Clc.Proof
