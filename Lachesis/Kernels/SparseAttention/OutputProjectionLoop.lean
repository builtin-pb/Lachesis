import Kernels.SparseAttention.OutputProjection

/-! # No output store inside the softmax iteration -/

namespace Lachesis.SparseAttention.Output.Projects
open Front Lachesis.SparseAttention.Tree

variable {k : KLaunch} {t : Thread k} {q : Tree} {ls : List (List Loc)}
  {i j r a x y z : Nat} {f : Nat → Nat} {moves : Bool}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 150

local macro "silentNode" : tactic =>
  `(tactic| (refine quiet ?_ (fun _ _ => ?_); · intro m u v r h; cases h; rfl))

theorem rescaled (rest : Projects q ls) : Projects (rescale t a q) ls := by
  silentNode
  refine fold (f := fun u => Tree.strip t a u) _ ?_ ?_
  · intro u tail go
    silentNode
    refine meet fun _ _ => ?_
    refine remembered fun _ => ?_
    silentNode
    exact meet fun _ _ => go
  · silentNode
    exact rest

theorem passed (rest : Projects q ls) : Projects (handoff t i j a moves f q) ls := by
  have tail : Projects (continuePV t j a moves
      (fence (.proxy (.sp .shared)) (arrive t.1 229552 i t.2 0 q))) ls := by
    unfold continuePV
    split
    · apply rescaled
      silentNode
      silentNode
      exact rest
    · silentNode
      silentNode
      exact rest
  have publish : Projects (publishP t f (continuePV t j a moves
      (fence (.proxy (.sp .shared)) (arrive t.1 229552 i t.2 0 q)))) ls := by
    unfold publishP
    silentNode
    apply fold
    · intro u tail go
      silentNode
      exact go
    · exact tail
  unfold handoff previousPV
  split
  · exact publish
  · silentNode
    exact publish

theorem exchanged {next : (Nat → Nat) → Tree} (rest : ∀ f, Projects (next f) ls) :
    Projects (exchangeScores t i next) ls := by
  have receive : ∀ (g : Nat → Nat) (word : Nat) (f : Nat → Nat), Projects (softStore t g
      (softAdd t i (fun l => if Nat.testBit word l then f l else negInf) next)) ls := by
    intro g word f
    unfold softStore
    apply fold
    · intro _ _ go
      silentNode
      exact go
    · refine meet fun _ _ => ?_
      iterate 8 silentNode
      refine remembered fun _ => ?_
      silentNode
      exact rest _
  have loaded : ∀ (f g : Nat → Nat), Projects (maskLoad t i fun word => softStore t g
      (softAdd t i (fun l => if word.testBit l then f l else negInf) next)) ls := by
    intro f g
    refine meet fun _ _ => ?_
    iterate 3 silentNode
    exact receive _ _ f
  unfold exchangeScores softFetch
  refine meet fun _ _ => ?_
  iterate 3 silentNode
  unfold scoreBlocks
  split <;> silentNode <;> silentNode <;> exact loaded _ _

theorem iteration {next : Nat → Nat → Nat → Tree}
    (rest : ∀ x y z, Projects (next x y z) ls) :
    Projects (softTile t r i j x y z next) ls := by
  apply exchanged
  intro _
  silentNode
  refine remembered fun _ => ?_
  silentNode
  refine meet fun _ _ => ?_
  silentNode
  refine remembered fun _ => ?_
  refine meet fun _ _ => ?_
  dsimp only
  split
  · refine remembered fun _ => ?_
    refine remembered fun _ => ?_
    exact passed (rest _ _ _)
  · refine remembered fun _ => ?_
    exact passed (rest _ _ _)

theorem loop {last : Nat → Nat → Nat → Tree} (n : Nat)
    (rest : ∀ x y z, Projects (last x y z) ls) :
    Projects (softTiles t r last i j n x y z) ls := by
  induction n generalizing i j x y z with
  | zero => exact rest _ _ _
  | succ n ih => exact iteration (fun _ _ _ => ih)

end Lachesis.SparseAttention.Output.Projects
