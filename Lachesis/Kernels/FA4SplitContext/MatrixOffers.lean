import Kernels.FA4SplitContext.MatrixScript

/-! # All lanes offer the same arguments at the same ordinals

The V and K broadcasts depend on the physical slot, including when
the index wraps. The first score batch uses eight meetings, a middle
round uses fourteen and the last uses twelve. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

variable {k j n : Nat}

private theorem afterSum {st par : Nat} (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => 0)::u) (sums (S.prog.env t) winner pc x i st par j ++ es) :=
  Tracks.append .sums rest

private theorem afterScore {st : Nat} (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => 0)::u) (scores (S.prog.env t) winner pc x i st ++ es) :=
  Tracks.append .scores rest

private theorem afterGive (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => 0)::u) (give (S.prog.env t) winner pc x b ++ es) :=
  Tracks.append .commit rest

def firstOffers (k : Nat) : List OfferAt :=
  [(1618,fun _ => loK ((2*k)%4)),(1620,fun _ => 0),(1621,fun _ => 0),(1698,fun _ => 0),
   (1704,fun _ => 64),(1706,fun _ => 0),(1783,fun _ => 0),(1787,fun _ => 0)]

def roundOffers : Nat → Nat → List OfferAt
  | k, 0 =>
    [(2063,fun _ => 0),(2067,fun _ => 0),(2082,fun _ => 32),(2083,fun _ => loV ((2*k+1)%4)),
     (2085,fun _ => 128),(2086,fun _ => 0),(2107,fun _ => 0),(2113,fun _ => 96),
     (2115,fun _ => 256),(2116,fun _ => 0),(2137,fun _ => 0),(2141,fun _ => 0)]
  | k, n+1 =>
    [(1814,fun _ => 32),(1815,fun _ => loV ((2*k+1)%4)),(1817,fun _ => 128),(1818,fun _ => 0),
     (1853,fun _ => loK ((2*k+1+1)%4)),(1855,fun _ => 0),(1932,fun _ => 0),
     (1938,fun _ => 96),(1940,fun _ => 256),(1941,fun _ => 0),(1962,fun _ => 0),
     (1967,fun _ => 0),(2044,fun _ => 0),(2048,fun _ => 0)] ++ roundOffers (k+1) n

set_option maxHeartbeats 900000 in
private theorem repeated :
    Tracks H t (roundOffers k n) (rounds (S.prog.env t) winner x k j n) := by
  induction n generalizing k j with
  | zero =>
    simp only [roundOffers,rounds,lastPair,List.cons_append,List.nil_append,List.append_assoc]
    refine .fence (afterGive (afterGive (.observe (.observe (.swap (.swap (.swap ?_)))))))
    refine afterSum (afterGive (.observe (.swap (.swap ?_))))
    exact afterSum (afterGive .commit)
  | succ n ih =>
    simp only [roundOffers,rounds,lower,upper,List.cons_append,List.nil_append,List.append_assoc]
    refine .observe (.observe (.swap (.swap (.swap ?_))))
    refine afterSum (.observe (.swap (afterScore (afterGive ?_))))
    refine .observe (.swap (.swap ?_))
    exact afterSum (afterGive (afterScore (afterGive (afterGive ih))))

theorem Tracks.visit :
    Tracks H t (firstOffers k ++ roundOffers k n) (Matrix.visit (S.prog.env t) winner x i k n) := by
  simp only [firstOffers,Matrix.visit,initialScores,nextScores,List.cons_append,List.nil_append,List.append_assoc]
  refine .observe (.observe (.swap (.swap (afterScore (afterGive ?_)))))
  exact .observe (.swap (afterScore (afterGive (afterGive repeated))))

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.visit
