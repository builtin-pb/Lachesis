import Proofs.Snapshot.Shared.Slice.Predict

/-!
# Read a tuple at one site

Reducing this lookup produces expressions in the launch and entry
parameters. The client can prove an equality on those expressions
symbolically, with no enumeration of the parameter domain.
-/
namespace Lachesis.Slice.Fragment
open Flow Project

def operands (b : Fragment) (ρ : Valuation) (p : Nat) (args : List (Src Nat)) :
    Option (List Nat) :=
  let view := b.view p
  if args.all (view.available p) then some ((args.map view.src).map (Term.eval ρ))
  else none

theorem Image.read {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {i j k p : Nat} {b : Fragment} {ρ cap : Valuation}
    {args : List (Src Nat)} {result : List Nat}
    (h : b.Image x i j ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (ok : b.operands ρ p args = some result)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) (atP : (x.st k).pc = p) :
    args.mapM ((x.st k).val e) = some result := by
  subst p
  unfold operands at ok
  dsimp only at ok
  split at ok
  · exact (Holds.reads (h.holds lo hi live) fix cfg ‹_›).trans ok
  contradiction

end Lachesis.Slice.Fragment
