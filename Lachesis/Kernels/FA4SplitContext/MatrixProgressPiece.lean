import Kernels.FA4SplitContext.MatrixProgressProbe

/-! # The initial eight meetings, fourteen per repeating pair and twelve at the end -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}
namespace Piece
variable {z g u st : Nat}

theorem nil : Piece x n m [] m := ⟨rfl,by simp⟩

theorem give : Piece x n m (Matrix.give e winner pc x off) (m+1) := by
  refine skip (by unfold Matrix.give only;split <;> simp) ?_
  unfold Matrix.give only
  split <;> rfl

theorem scores : Piece x n m (Matrix.scores e winner pc x u st) (m+1) := by
  apply skip
  · simp only [Matrix.scores,List.forall_mem_cons,Silent.meet,Silent.fence,true_and]
    intro y hy
    obtain ⟨i,_,at_⟩ := List.mem_flatMap.mp hy
    exact Silent.election Silent.product _ at_
  simp only [Matrix.scores,products,List.range'_succ,List.range'_zero,List.flatMap_nil,
    List.flatMap_cons,only]
  split_ifs <;> rfl

theorem sums
    (test : Probe x n (m+1) (shared x (128+8*u) 8) (Phase.odd .parity (j%2))) :
    Piece x n m (Matrix.sums e winner pc x u st (j%2) j) (m+1) := by
  rw [Matrix.sums]
  refine swap ?_
  simp only [← List.cons_append]
  refine append (i:=m+1) (append (i:=m+1) (append (i:=m+1) (skip ?_ ?_) (poll test (skip ?_ ?_))) (skip ?_ ?_))
    (skip ?_ ?_)
  all_goals first | rfl | (unfold only;split_ifs <;> first | rfl | simp [sum]) | simp

private theorem start :
    Piece x n 0 (initialScores e winner x 0 0 ++ nextScores e winner x 0 0) (cursor 0) := by
  unfold initialScores nextScores
  refine append (poll (.query (h:=0) (by decide) (by decide)) (poll (.ring (k:=0) (by omega) (by change 0<8;decide)
    (by omega)) (swap (swap (append scores give))))) ?_
  exact poll (.query (h:=1) (by decide) (by decide)) (swap (append (append scores give) give))

private theorem regular (hj : j<n) :
    Piece x n (cursor j) (lower e winner x j j ++ upper e winner x j j) (cursor (j+1)) := by
  have hu : j≤n := hj.le
  have a : Probe x n (cursor j)
      (shared x (fullOff (2*j+1)) 8) (Phase.odd .parity (consumer (2*j+1))) :=
    .ring (by omega) (by unfold releaseRank cursor;split_ifs <;> omega)
      (by unfold releaseRank cursor;split_ifs <;> omega)
  have b : Probe x n (cursor j+4)
      (shared x (fullOff (2*j+1+1)) 8) (Phase.odd .parity (consumer (2*j+1+1))) :=
    .ring (by omega) (by unfold releaseRank cursor;split_ifs <;> omega)
      (by unfold releaseRank cursor;split_ifs <;> omega)
  have low {m} (h : m=cursor j ∨ m=cursor j+7) :
      Probe x n m (shared x (if m=cursor j then 112 else 120) 8) (Phase.odd .parity (j%2)) := by
    rcases h with rfl|rfl
    · rw [if_pos rfl]
      exact .prob (w:=.lower) (h:=0) (by decide) hu (by intro h;cases h) le_rfl (by omega)
        (by simp only [scoreRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel];omega)
    rw [if_neg (by omega)]
    exact .prob (w:=.lower) (h:=1) (by decide) hu (by intro h;cases h) (by omega) (by omega)
      (by simp only [scoreRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel];omega)
  have h0 : Probe x n (cursor j) (shared x 112 8) (Phase.odd .parity (j%2)) :=
    by simpa using low (Or.inl rfl)
  have h1 : Probe x n (cursor j+7) (shared x 120 8) (Phase.odd .parity (j%2)) :=
    by simpa using low (Or.inr rfl)
  have q0 : Probe x n (cursor j+4) (shared x (128+8*0) 8) (Phase.odd .parity (j%2)) :=
    .prob (w:=.upper) (h:=0) (by decide) hu (by intro h;cases h) (by omega) (by omega)
      (by simp only [scoreRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel];omega)
  have q1 : Probe x n (cursor j+10) (shared x (128+8*1) 8) (Phase.odd .parity (j%2)) :=
    .prob (w:=.upper) (h:=1) (by decide) hu (by intro h;cases h) (by omega) (by omega)
      (by simp only [scoreRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel];omega)
  unfold lower upper
  rw [show cursor (j+1)=cursor j+14 by unfold cursor;omega]
  refine append (poll a (poll h0 (swap (swap (swap (append
    (append (append (sums q0) (poll b (swap nil))) scores) give)))))) ?_
  exact poll h1 (swap (swap (append (append (append (append
    (sums q1) give) scores) give) give)))

private theorem last :
    Piece x n (cursor n) (lastPair e winner x n n) (cursor n+12) := by
  have a : Probe x n (cursor n+2)
      (shared x (fullOff (2*n+1)) 8) (Phase.odd .parity (consumer (2*n+1))) :=
    .ring (by omega) (by unfold releaseRank cursor;split_ifs <;> omega)
      (by unfold releaseRank cursor;split_ifs <;> omega)
  have h0 : Probe x n (cursor n+2) (shared x 112 8) (Phase.odd .parity (n%2)) :=
    .prob (w:=.lower) (h:=0) (by decide) le_rfl (by intro h;cases h) (by omega) (by omega) (by omega)
  have h1 : Probe x n (cursor n+7) (shared x 120 8) (Phase.odd .parity (n%2)) :=
    .prob (w:=.lower) (h:=1) (by decide) le_rfl (by intro h;cases h) (by omega) (by omega) (by omega)
  have q0 : Probe x n (cursor n+6) (shared x (128+8*0) 8) (Phase.odd .parity (n%2)) :=
    .prob (w:=.upper) (h:=0) (by decide) le_rfl (by intro h;cases h) (by omega) (by omega) (by omega)
  have q1 : Probe x n (cursor n+10) (shared x (128+8*1) 8) (Phase.odd .parity (n%2)) :=
    .prob (w:=.upper) (h:=1) (by decide) le_rfl (by intro h;cases h) (by omega) (by omega) (by omega)
  simp only [lastPair,List.append_assoc,List.cons_append,List.nil_append]
  refine append (xs:=[fenceAt 2062 (.thread .release .cta)]) (skip (by simp) rfl)
    (append give (append give (poll a (poll h0 (swap (swap (swap ?_)))))))
  exact append (sums q0) (append give (poll h1 (swap (swap
    (append (sums q1) (append give give))))))

private theorem rest (hj : j+k=n) :
    Piece x n (cursor j) (rounds e winner x j j k) (cursor n+12) := by
  induction k generalizing j with
  | zero => subst n;exact last
  | succ k ih =>
    rw [rounds]
    exact append (regular (by omega)) (ih (j:=j+1) (by omega))

theorem visit : Piece x n 0 (Matrix.visit e winner x 0 0 n) (cursor n+12) :=
  append start (rest (by omega))

end Piece
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Piece.visit
