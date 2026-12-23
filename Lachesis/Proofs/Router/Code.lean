import Proofs.Router.Cursor
import Lean

/-!
# Random access to the router's decoded instructions in proofs

Quote the decoder result as a balanced decision tree so a literal PC
reduces in a few comparisons. This quotation is untrusted. `code_eq`
checks equality to the entire decoded body, including unreachable PCs.
-/

namespace Lachesis.Router
open Front Flow

open Lean Elab Term in
private def quoteRouter : TermElabM Expr := do
  let .ok d := decodeKernelText text | throwError "router decode failed"
  let lines := d.body.toArray
  let fmt := fun (f : Lachesis.Float.Fmt) => (repr f).pretty 10000
  let rec tree (fuel lo hi : Nat) : String :=
    match fuel with
    | 0 => "(none, Lachesis.Instr.exit)"
    | n+1 =>
      if hi ≤ lo+1 then
        (((repr (lines[lo]?.getD (none,.exit))).pretty 10000).replace (fmt Lachesis.Float.f32) "Lachesis.Float.f32").replace
          (fmt Lachesis.Float.bf16) "Lachesis.Float.bf16"
      else
        let m := (lo + hi) / 2
        s!"(if i < {m} then {tree n lo m} else {tree n m hi})"
  let src := "fun i : Nat => " ++ tree (Nat.log2 lines.size + 2) 0 lines.size
  let .ok stx := Parser.runParserCategory (← getEnv) `term src | throwError "cannot quote router"
  elabTerm stx (some (← elabType (← `(Nat → Lachesis.Flow.Line))))

open Lean Elab Term in
elab "routerInstructions%" : term => quoteRouter

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
def instruction : Nat → Flow.Line := routerInstructions%

theorem code_eq {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    d.body = (List.range 692).map instruction := by
  have h : (decodeKernelText text).toOption.map (·.body) =
      some ((List.range 692).map instruction) := by native_decide
  rw [hd] at h
  exact Option.some.inj h

theorem Challenge.fetch {ℓ : KLaunch} {d : KDecoded} (y : Challenge ℓ d) {pc : Nat} {l : Flow.Line}
    (hp : pc < 692) (hl : instruction pc = l) : y.env.code[pc]? = some l := by
  change d.body[pc]? = _
  rw [code_eq y.hd,List.getElem?_map,List.getElem?_range hp,Option.map_some,hl]

#print axioms code_eq

end Lachesis.Router
