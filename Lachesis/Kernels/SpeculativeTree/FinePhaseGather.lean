import Kernels.SpeculativeTree.FinePhaseAllow
import Kernels.SpeculativeTree.FineTotal

/-! # The thread zero gather and the publication read -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName read)
open Chunk (width firstWord weights)
variable {S : Launches} {t : S.Thread} {x : Batch} {c : Nat}

def gatherAllow (t : S.Thread) (f : Nat → Nat) (r : Record) :=
  ∀ g < 9, ∀ u, r = warpRead (S:=S) t g u →
    ∀ i < width g, u.own i = .num (f (firstWord g+i))

private def firstByte (r : Record) : Option Location := do
  let .acc a ← (← r.own.head?).head? | none
  a.fp.head?

private theorem first_byte (t : S.Thread) (g : Nat) (u : Told) :
    firstByte (warpRead (S:=S) t g u) =
      some (some t.1.val,.byte dynName (some (t.2.1.val,none)) (32+4*firstWord g)) := by
  match g with
  | 0 | 1 | _+2 => rfl

private def wordAt (r : Record) (i : Nat) : Option Val := do
  let xs ← r.own.head?
  let .acc a ← xs[i]? | none
  a.op.rv?

private theorem read_word (t : S.Thread) (g : Nat) (u : Told) (i : Nat) (hi : i < width g) :
    wordAt (warpRead (S:=S) t g u) i = some (u.own i) := by
  match g with
  | 0 | 1 | _+2 => simp only [width] at hi; interval_cases i <;> rfl

theorem gatherOK (f : Nat → Nat) :
    GatherReads (S:=S) t f (checkOffers (fun _ => none) (gatherAllow (S:=S) t f)) := by
  intro g hg u
  have eq : checkOffers (fun _ => none) (gatherAllow (S:=S) t f) (warpRead (S:=S) t g u) =
      gatherAllow (S:=S) t f (warpRead (S:=S) t g u) := by
    match g with
    | 0 | 1 | _+2 => rfl
  rw [eq]
  constructor
  · intro h; exact h _ hg u rfl
  intro h g' hg' u' e i hi
  have loc := congrArg firstByte e
  simp only [first_byte,Option.some.injEq,Prod.mk.injEq,Loc.byte.injEq,true_and] at loc
  have same : g = g' := by unfold firstWord at loc; split at loc <;> split at loc <;> omega
  subst g'
  have val := congrArg (fun r => wordAt r i) e
  simp only [read_word t g _ i hi,Option.some.injEq] at val
  exact val.symm.trans (h i hi)

def totalAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  checkOffers (fun _ => none) (gatherAllow (S:=S) t (warpSum x t.2.1.val c))

theorem totalOK : TotalReads (S:=S) x t c (totalAllow (S:=S) x t c) :=
  ⟨fun _ => gatherOK _,checkedBar rfl⟩

def sumAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  oneRead (S:=S) t dynName 2060 (chunkSum (weights x t.2.1.val) c)

theorem sumOK : TotalWord (S:=S) x t c (sumAllow (S:=S) x t c) :=
  fun v => oneRead_iff _ _ _ v

end Lachesis.SpeculativeTree.Fine
