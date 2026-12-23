import Proofs.Kit.One
import Front.Prog

/-! # The final bytes of a kernel -/

namespace Lachesis

open Front

/-- Bytes `ls` hold word `w` at the end of `X`: what their coherence-last writes return (`Exec.Returns`), read as
`HangAt` reads a waiting event's bytes (`Model/Model.lean`, `HangAt`) and the litmus runner a final condition
(`Tools/Audit.lean`, `finalHolds`). -/
def Ends {I : Ids} [I.One] {E : Type} (X : Exec I E) (ls : List I.Loc) (w : Nat) : Prop :=
  X.Returns (fun e l => l ∈ ls ∧ X.Writes e ∧ X.In e l ∧ ∀ e', X.Writes e' → X.In e' l → ¬X.co e e') ls (.num w)

/-- The `k` global bytes from address `a`, each an allocation's (`KLaunch.allocLoc`). -/
def bytesAt (ℓ : KLaunch) (a k : Nat) : Option (List Loc) := (List.range k).mapM fun j => ℓ.allocLoc 1 (a + j)

end Lachesis
