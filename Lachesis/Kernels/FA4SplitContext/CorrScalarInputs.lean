import Kernels.FA4SplitContext.CorrScalarResult
import Kernels.FA4SplitContext.W15All

/-! # The row statistics actually used by correction

The word at the last gate couples the full sequence of softmax updates
to the denominator. Earlier gates read the correction for the next
matrix product in reverse countdown order. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec Partial
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t s : S.Thread} {u : Nat}

theorem Block.statistics (F : Frame H) (C : Soft.Certified H)
    (A : (Soft.Link.plan H t.2.1.val u).Rules H.X)
    (P : Along 0 (Soft.trace p f s B (Soft.actual H s B)) (H.runs s))
    (Q : Along 0 (B.itinerary H t) (H.runs t)) (ps : H.Present s) (pt : H.Present t)
    (hs : s.1.val=1) (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (same : t.2.1.val=s.2.1.val) (who : s.2.2.val=t.2.2.val%128+128*u) :
    let D := Soft.actual H s B
    let Y := Block.finals H B t u
    D.done (f.ℓ.arg 12) (high c B.b B.s) (c.nk B.b) (Soft.size B-1) Y.ref Y.total ∧
    ∀ j, j+1 < Soft.size B →
      (Block.factors H B t (turns c B.b B.s-(j+1)) u).factor (S.prog.env t).lane =
        D.scale (j+1) := by
  have pos := (Soft.extent B H.contract).1
  have read : ∀ {j d}, B.Word j d →
      B.wordClaim (Soft.actual H s B) j d (B.wordValue H t j u d) :=
    fun h => Block.transferred_word F C A P Q ps pt hs ht hw hu owner same who h
  have last : Soft.size B = turns c B.b B.s+1 := by rw [B.turns_size]; omega
  have after : ¬ Soft.size B ≤ turns c B.b B.s := by omega
  constructor
  · have total := read (j:=Soft.size B) (d:=0) ⟨pos,by omega,.inl rfl⟩
    have ref := read (j:=Soft.size B) (d:=1) ⟨pos,by omega,.inr ⟨last,rfl⟩⟩
    simp only [Block.wordClaim,Block.wordValue,after,↓reduceIte] at total
    simp only [Block.wordClaim,Block.wordValue,after,show (1:Nat) ≠ 0 by decide,↓reduceIte] at ref
    rw [total,H.contract.scale]
    exact ref
  intro j lt
  have scale := read (j:=j+1) (d:=0) ⟨by omega,by omega,.inl rfl⟩
  rw [Block.wordClaim,if_pos rfl,if_neg lt.ne,Block.wordValue,if_pos (by omega)] at scale
  exact scale

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.statistics
