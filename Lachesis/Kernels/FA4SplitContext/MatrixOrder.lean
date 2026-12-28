import Kernels.FA4SplitContext.MatrixLoop

/-! # The two Q waits precede release of Q and publication of A

Every lane waits and fences. Only the elected lane issues the commits.
This order is independent of the number of intervening key blocks. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {winner : Fin 32} {x k j t i : Nat}

private theorem later {xs ys zs : List (Entry Location)} (h : List.Sublist xs zs) :
    List.Sublist xs (ys ++ zs) :=
  List.Sublist.append (List.nil_sublist _) h

private theorem posting {pc off : Nat} :
    List.Sublist (only e winner (signal (pc+3) x off)) (give e winner pc x off) :=
  List.Sublist.cons _ (List.Sublist.refl _)

private theorem publication :
    List.Sublist
      (fenceAt 2062 (.thread .release .cta) ::
        (only e winner (signal 2066 x 16) ++ (only e winner (signal 2070 x 24) ++
          (only e winner (signal 2110 x 160) ++ only e winner (signal 2140 x 168)))))
      (rounds e winner x k j t) := by
  induction t generalizing k j with
  | succ t ih =>
    simp only [rounds,List.append_assoc]
    exact later (later (ih (k:=k+1) (j:=j+1)))
  | zero =>
    simp only [rounds,lastPair,List.append_assoc]
    refine List.Sublist.cons₂ _ ?_
    refine List.Sublist.append (posting (pc:=2063)) ?_
    refine List.Sublist.append (posting (pc:=2067)) ?_
    refine later (later ?_)
    refine List.Sublist.append (posting (pc:=2107)) ?_
    refine later (later ?_)
    rw [← List.append_nil (only e winner (signal 2140 x 168))]
    exact List.Sublist.append (posting (pc:=2137)) (List.nil_sublist _)

theorem order :
    List.Sublist
      (observe 1608 (shared x 0 8) (Phase.odd .parity (i%2)) ::
       observe 1702 (shared x 8 8) (Phase.odd .parity (i%2)) ::
       fenceAt 2062 (.thread .release .cta) ::
        (only e winner (signal 2066 x 16) ++ (only e winner (signal 2070 x 24) ++
          (only e winner (signal 2110 x 160) ++ only e winner (signal 2140 x 168)))))
      (visit e winner x i k t) := by
  simp only [visit,List.append_assoc]
  rw [initialScores,List.cons_append]
  refine List.Sublist.cons₂ _ (later ?_)
  rw [nextScores,List.cons_append]
  exact List.Sublist.cons₂ _ (later publication)

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.order
