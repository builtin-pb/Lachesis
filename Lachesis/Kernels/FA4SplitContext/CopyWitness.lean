import Kernels.FA4SplitContext.CopyClassWriter
import Kernels.FA4SplitContext.CopyTransfers
import Kernels.FA4SplitContext.MatrixShared

/-! # A completed transfer touching an operand has the expected strip index -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}
open Soft.Link (Stage)
namespace Runner
variable {R : Runner H B t} {q w z : H.E} {v : Val} {a b s : Nat} {sel : Bool}
variable {n col row h off sig o len j' : Nat} {act : Access Location H.E .unit}

theorem Posting.strip {x : Buffer} (post : R.Posting i z x n col row h off sig)
    (U : H.Units) (ex : ∃ q k e, H.X.ev e=.own t q k .exit)
    (lo : 3072≤o) (rd : Matrix.Fetch H t.2.1.val o len q)
    (unit : H.X.ev w=.unit z act) (wr : H.X.Writes w) (ov : H.X.Overlap w q) :
    R.StripWrite i w := by
  obtain ⟨l,hw,hq⟩ := ov
  obtain ⟨o',rfl,le,_⟩ := rd.inside _ hq
  have same {j} (b : R.StripWrite j w) : R.StripWrite i w := by
    obtain ⟨z',_,ev,action⟩ := b.position ex
    have eq : z=z' := by
      rcases action with ⟨_,he⟩|he <;> exact (Event.unit.inj (unit.symm.trans he)).1
    subst z'
    have idx := (Prod.mk.inj (Event.own.inj (post.1.symm.trans ev)).2.1).2
    exact R.strict.injective idx ▸ b
  rcases R.writer U (by omega) unit hw wr with
    ⟨_,_,_,_,strip⟩|⟨_,_,_,_,strip⟩|⟨_,_,_,_,strip⟩ <;> exact same strip

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Posting.strip
