import Proofs.FA4Clc.Steer.Account
import Proofs.Kit.Barriers.Wait.Peers

/-! # The two cases of the safety proof have the same source of work -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}

variable (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
  (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
  (ha : ℓ.Admits d) (hr : (ℓ.prog d).Runs runs)
  (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
  (he : (ℓ.prog d).Executes runs G)

include hd block single maps ha hr tape he

theorem admitted (checked : Checked d g) (walk : steering d g)
    (adm : G.Admitted) (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) :
    Account g G name tape (fun t => (runs t).length) :=
  account hd block single maps ha checked walk hr (Exec.Protocol.Prefix.full he) adm inj hn
    (no_retry hd block single maps hr tape he adm) (LoadedPrefix.full he) (fun _ => le_rfl)
    (CutReads.full he.upTo) (Includes.full G name)

theorem restricted (checked : Checked d g) (walk : steering d g)
    (hang : G.HangAt D) (hp : G.RestrictsTo D H) (adm : H.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)) :
    ∃ stop, Account g H (name ∘ Subtype.val) tape stop ∧
      (∀ t, stop t = (runs t).length ∨
        ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ stop t = m+1) ∧
      (∀ t, (∀ e, G.thOf e = some t → D e) → stop t = (runs t).length) := by
  obtain ⟨stop,loads,le,ends,full⟩ := stopped he hang hp tape
  have named := Report.restriction hp hn
  exact ⟨_,account hd block single maps ha checked walk hr (Exec.Protocol.Prefix.stall he hang hp)
    adm (inj.comp Subtype.val_injective) named (stalled hd block single maps hr tape he hang hp adm)
    loads le (CutReads.stall he hang hp ends) (Includes.stall hr he hang hp named ends),ends,full⟩

omit tape in
/-- No control, placement, ordinal or address-separation assumptions. -/
theorem limits (adm : G.Admitted) :
    (∀ t, (runs t).length ≤ bound ℓ d) ∧ ¬G.UnwaitedPhase ∧ ¬G.RetryCancel ∧
    Guarded (ℓ := ℓ) G "__dynamic_shmem__0" shared (fun _ => true) ∧
    ∀ (j : Fin ℓ.nctas) l, l ∈ span "__dynamic_shmem__0" j 2352 16 → ∀ done, G.Protected l done := by
  obtain ⟨_,checked,walk,_⟩ := identified hd
  obtain ⟨_,inj,_,hn,_⟩ := he.upTo
  choose tape _ using fun t => prefer_exit (hr.1 t)
  have all := admitted hd block single maps ha hr tape he checked walk adm inj hn
  exact ⟨all.length,all.placement.no_window adm he.upTo.finite_noninitial,all.facts.allowed,
    all.guarded,all.facts.bytes⟩

#print axioms limits
#print axioms restricted
end Lachesis.FA4Clc.Proof
