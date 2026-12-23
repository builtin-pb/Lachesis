import Proofs.FA4.Theorem
import Proofs.FA4Clc.Theorem
import Proofs.AdamW.Theorem
import Proofs.Router.Theorem
import Proofs.SealKV.Sample
import Proofs.Snapshot.Fp8Gemm.Theorem
import Proofs.Snapshot.Fp4Gemm.Theorem
import Proofs.Snapshot.Sampling.Theorem
import Proofs.Snapshot.Fp8Cast.Theorem
import Proofs.Small.BarHandoff.Claim
import Proofs.Small.CopyHandoff.Theorem
import Proofs.Small.LastArriver.Theorem
import Proofs.Small.MbHandoff.Theorem
import Proofs.Small.MmaHandoff.Theorem
import Proofs.Small.RingKernel.Theorem
import Proofs.Small.T04.Claim

/-!
# A kernel's contract states the host's launch, not the program's runs

Each kernel's claim is `Front.KernelClaim text C`, whose contract `C` states only what the host establishes about a
launch: its sizes, grid, parameter words, buffers and initial memory. A contract that reached the program's semantics
or its code could assume what the claim concludes. This file fails to build unless each claim in `claims` has that form
and its contract reaches no `forbidden` constant, following every definition of the package, trusted or not, and the
statements of theorems. Contracts stating safety or reading the code by destructuring are caught (`bad`, `badBody`).
-/

namespace Lachesis.ContractLint

open Lean

/-- What a contract may not reach: the semantics (`Model.Step`'s steps, runs, programs, safety and realizability;
`Model.Model`'s executions) and the decoded code (`KDecoded.body`, or `KDecoded.rec`, through which a match reads it). -/
def forbidden (env : Environment) (n : Lean.Name) : Bool :=
  [``Front.KDecoded.body, ``Front.KDecoded.rec].contains n ||
    (env.getModuleIdxFor? n).any fun i => [`Model.Step, `Model.Model].contains env.header.moduleNames[i.toNat]!

/-- Whether the check reads `n`'s definition: one of the package's, or this file's. -/
def own (env : Environment) (n : Lean.Name) : Bool :=
  (env.getModuleIdxFor? n).all fun i =>
    [`Model, `Front, `Proofs, `Tests].any (·.isPrefixOf env.header.moduleNames[i.toNat]!)

/-- The forbidden constants that the constants `cs` reach through the definitions, inductive types and constructors
`own` reads. A theorem's proof adds no meaning, so only its statement is read. -/
partial def reached (env : Environment) (cs : List Lean.Name) : List Lean.Name := go cs {} []
where
  go : List Lean.Name → Lean.NameSet → List Lean.Name → List Lean.Name
    | [], _, bad => bad
    | c :: todo, seen, bad =>
      if seen.contains c then go todo seen bad
      else if forbidden env c then go todo (seen.insert c) (c :: bad)
      else if !own env c then go todo (seen.insert c) bad
      else
        let next := match env.find? c with
          | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
          | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
          | some i => i.type.getUsedConstants
          | none => #[]
        go (next.toList ++ todo) (seen.insert c) bad

/-- The kernels' claims. -/
def claims : List Lean.Name := [``FA4.claim, ``FA4Clc.causal, ``Adam.claim, ``Router.claim, ``SealKV.claim,
  ``Gemm.claimed, ``Fp4.claimed, ``Samp.kernel, ``Cast.kernel_claim,
  ``BarHandoff.claim, ``CopyHandoff.claim, ``LastArriver.claim, ``MbHandoff.claim, ``MmaHandoff.claim,
  ``RingKernel.claim, ``T04.claim]

/-- A contract that states safety. -/
def bad (ℓ : Front.KLaunch) (d : Front.KDecoded) : Prop := (ℓ.prog d).Safe

/-- A contract that reads the code by destructuring. -/
def badBody (_ : Front.KLaunch) (d : Front.KDecoded) : Prop := match d with | { body, .. } => body.length = 1

run_cmd do
  let env ← getEnv
  for c in claims do
    let some (.thmInfo v) := env.find? c | throwError m!"{c} is no theorem"
    unless v.type.isAppOfArity ``Front.KernelClaim 2 do throwError m!"{c} is not stated as `KernelClaim text C`"
    let found := reached env v.type.appArg!.getUsedConstants.toList
    unless found.isEmpty do throwError m!"{c}'s contract reaches {found}, which a contract may not"
  for b in [``bad, ``badBody] do
    if (reached env [b]).isEmpty then throwError m!"the check misses {b}"

end Lachesis.ContractLint
