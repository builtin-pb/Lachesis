import Proofs.Snapshot.Shared.Project.Vote

/-! # An election under a previously loaded full mask -/

namespace Lachesis.Project
open Flow Front Warp

structure Nomination (d : KDecoded) (p : Nat) (mask dst pred' : Nat) (load : Nat) : Prop where
  before : load < p
  value : d.body[load]? = some (none,.alu .mov mask [.imm full])
  saved : Interval.check ⟨load+1,p,[mask]⟩ d.body
  pick : d.body[p]? = some (none,.elect dst pred' (.reg mask))

namespace Nomination
variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}
  {x : Trace ((ℓ.prog d).env t) (runs t)} {i p mask dst pred' load : Nat}
  (site : Nomination d p mask dst pred' load)
  (whole : ℓ.nthreads % 32 = 0) (win : Elections ℓ d runs wins)
  (start : x.st 0 = ((ℓ.prog d).env t).start)
  (pc : (x.st i).pc = p)
local notation "env" => Prog.env (ℓ.prog d) t

include site start pc

theorem fullMask (live : i ≤ (runs t).length) :
    (x.st i).val env (.reg mask) = some full :=
  x.calculate (xs := [full]) start rfl live site.saved site.value
    (site.before.trans_eq pc.symm) pc.le (fun _ _ _ => rfl)

include whole win
theorem ready (live : i ≤ (runs t).length) (clean : (x.st i).fault = false) :
    Ready env (x.st i) :=
  Trace.canElect whole win start site.pick pc live clean (site.fullMask start pc live)

theorem result (live : i < (runs t).length) (clean : (x.st i).fault = false)
    (post : (x.st (i+1)).fault = false) :
    (x.st (i+1)).pc = (x.st i).pc+1 ∧ (x.st (i+1)).regs pred' = some (wins t).toNat :=
  Trace.elected whole win start site.pick pc live clean post (site.fullMask start pc live.le)

end Nomination
end Lachesis.Project
