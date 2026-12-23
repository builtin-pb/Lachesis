import Proofs.Snapshot.Shared.Project.Nomination
import Proofs.Snapshot.Shared.Slice.Fragment

/-! # Supplying the results of several elections to one register slice -/
namespace Lachesis.Project
open Front Flow Warp

structure Ballot where
  pc : Nat
  dst : Nat
  out : Nat
  mask : Nat
  load : Nat
  deriving DecidableEq

namespace Ballot

def Good (d : KDecoded) (b : Ballot) := Nomination d b.pc b.mask b.dst b.out b.load

instance (d : KDecoded) (b : Ballot) : Decidable (Good d b) :=
  decidable_of_iff (b.load < b.pc ∧
    d.body[b.load]? = some (none,.alu .mov b.mask [.imm full]) ∧
    Interval.check ⟨b.load+1,b.pc,[b.mask]⟩ d.body ∧
    d.body[b.pc]? = some (none,.elect b.dst b.out (.reg b.mask)))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.before,h.value,h.saved,h.pick⟩⟩

def supply (bs : List Ballot) (v : Nat) :=
  bs.map fun b => (b.pc,b.out,Term.var v)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}
  {x : Trace ((ℓ.prog d).env t) (runs t)} {i var : Nat} {frag : Slice.Fragment} {ρ : Valuation}
  {bs : List Ballot}

theorem supplied (whole : ℓ.nthreads % 32 = 0) (win : Elections ℓ d runs wins)
    (start : x.st 0 = ((ℓ.prog d).env t).start)
    (sites : ∀ b ∈ bs, b.Good d) (fields : frag.supplied = supply bs var)
    (value : ρ var = (wins t).toNat)
    (live : i < (runs t).length) (clean : (x.st i).pc ∈ bs.map Ballot.pc → (x.st i).fault = false)
    (post : (x.st (i+1)).fault = false) :
    frag.Supplied (x.st i) (x.st (i+1)) ρ := by
  intro r m mem
  rw [fields,supply,List.mem_map] at mem
  obtain ⟨b,hb,eq⟩ := mem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨pc,rfl,rfl⟩ := eq
  have on := clean (List.mem_map.mpr ⟨_,hb,pc⟩)
  obtain ⟨go,result⟩ := Nomination.result (sites b hb) whole win start pc.symm live on post
  exact ⟨go,by rw [Term.eval,value,result]⟩

end Ballot
end Lachesis.Project
