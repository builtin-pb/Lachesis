import Proofs.Snapshot.Shared.Slice.Operands

/-!
# Freeze inputs before doing arithmetic

For a word expression like a masked displacement, unfolding arithmetic
on an open variable can dwarf the cost of checking the slice. Check the
term separately so a small arithmetic lemma can be applied literally.
-/
namespace Lachesis.Slice.Fragment
open Flow Project

def capture (b : Fragment) (ρ : Valuation) (p : Nat) (args : List (Src Nat)) :
    Option (List Term) :=
  let view := b.view p
  if args.all (view.available p) then
    some ((args.map view.src).map (Term.bind (Term.lit ∘ ρ)))
  else none

def value := Term.eval (fun _ => 0)

private theorem captured (ρ : Valuation) (t : Term) :
    value (t.bind (Term.lit ∘ ρ)) = t.eval ρ := by
  apply Term.eval_bind (allow:=fun _ => true) (fun _ _ => rfl)
  induction t <;> simp_all only [Term.supported,Bool.and_self]

private theorem evaluated (b : Fragment) (ρ : Valuation)
    (p : Nat) (args : List (Src Nat)) :
    (b.capture ρ p args).map (List.map value) = b.operands ρ p args := by
  have eval : value ∘ Term.bind (Term.lit ∘ ρ) = Term.eval ρ := funext (captured ρ)
  unfold capture operands
  dsimp only
  split
  · rw [Option.map_some,List.map_map,eval]
  rfl

theorem operands_of_capture {b : Fragment} {ρ : Valuation}
    {p : Nat} {args : List (Src Nat)} {terms : List Term} {ns : List Nat}
    (raw : b.capture ρ p args = some terms) (result : terms.map value = ns) :
    b.operands ρ p args = some ns := by
  rw [← evaluated,raw,Option.map_some,result]

/-- Match symbolic operands with a smaller arithmetic query, without
restating any intermediate expressions or registers. -/
theorem agree {b : Fragment} {ρ ν : Valuation} {p : Nat} {args : List (Src Nat)}
    (same : b.capture ρ p args = b.capture ν p args) :
    b.operands ρ p args = b.operands ν p args := by
  rw [← evaluated,← evaluated,same]

end Lachesis.Slice.Fragment
