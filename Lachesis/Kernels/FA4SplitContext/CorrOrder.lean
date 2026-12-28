import Kernels.FA4SplitContext.CorrThread

/-! # The program order of all correction actions after the rescale loop
Branching drops stores, four loads, or the elected arrival. All other
actions retain their order, including both 128-thread barriers. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {p f a : Launched} {c : FA4SplitContext.Call}
  (B : Block c) (t : S.Thread) (F : Nat → Final) (z : Nat → Packed)

private def storePositions (u j : Nat) :=
  let pc := resume u j-4
  [pc,pc+1,pc+2,pc+3]

private def stagePositions (u : Nat) : List Nat :=
  let w := 4044+609*u
  let first := resume u 0-8
  let out := storePositions u
  [4035+606*u,4036+606*u,4037+609*u,4038+609*u,4039+609*u,w,w+1,w+2] ++
  ((List.range 16).flatMap fun j => [vecPC u j,writePC u j 0,writePC u j 1]) ++
  [done u,done u+1,done u+2,done u+3] ++
  ((List.range 28).map fun i => 4456+606*u+i) ++
  ([first,first+1,first+2,first+3] ++ out 0) ++
    out 1 ++ out 2 ++ out 3 ++ out 4 ++ out 5 ++ out 6 ++ out 7

private def lastPositions :=
  [5242,5277,5289,5291,5292,5296,5299,5300,5303,5306,5307]

set_option maxRecDepth 8192 in
private theorem ordered :
    (stagePositions 0 ++ (stagePositions 1 ++ lastPositions)).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise]
  decide +kernel

private theorem later_order (k : KLaunch) (u j : Nat) :
    List.Sublist ((B.later k t.2.2.val u j (z u)).map Entry.pc) (storePositions u j) := by
  unfold later
  split
  · exact List.Sublist.refl _
  exact List.nil_sublist _

set_option maxRecDepth 16384 in
private theorem stage_order (k : KLaunch) (u : Nat) :
    List.Sublist ((B.stageOut k t u (F u) (z u)).map Entry.pc) (stagePositions u) := by
  have first : List.Sublist ((B.firstRow k t.2.1.val t.2.2.val u (z u)).map Entry.pc)
      ([resume u 0-8,resume u 0-8+1,resume u 0-8+2,resume u 0-8+3] ++ storePositions u 0) := by
    unfold firstRow
    split
    · rw [List.map_append]
      exact List.Sublist.refl _
    exact List.nil_sublist _
  unfold stageOut distribution publish stagePositions
  simp only [List.map_append,List.append_assoc]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  refine List.Sublist.append (List.Sublist.refl _) ?_
  refine List.Sublist.append (List.Sublist.refl _) ?_
  refine List.Sublist.append (List.Sublist.refl _) ?_
  rw [← List.append_assoc [_,_,_,_] (storePositions u 0)]
  refine List.Sublist.append first ?_
  repeat' refine List.Sublist.append (later_order B t z k u _) ?_
  exact later_order B t z k u 7

private theorem last_order (k : KLaunch) (winner : Fin 32) :
    List.Sublist ((B.logs k t.2.2.val t.2.1.val F ++
      handoff (S.prog.env t) (Tile.shared t.2.1.val) winner c.batch).map Entry.pc) lastPositions := by
  unfold logs putLog handoff
  split_ifs
  all_goals
    first
    | exact List.Sublist.refl _
    | refine List.Sublist.cons₂ _ ?_
      first | refine List.Sublist.cons₂ _ ?_ | refine List.Sublist.cons _ ?_
      first | refine List.Sublist.cons₂ _ ?_ | refine List.Sublist.cons _ ?_
      refine List.Sublist.cons₂ _ (List.Sublist.cons₂ _ ?_)
      first | exact List.Sublist.refl _ | exact List.Sublist.cons _ (List.Sublist.refl _)

theorem ending_order :
    (B.ending p f t F z).Pairwise (fun x y => x.pc < y.pc) := by
  have sorted : ((B.ending p f t F z).map Entry.pc).Pairwise (· < ·) →
      (B.ending p f t F z).Pairwise (fun x y => x.pc < y.pc) := List.pairwise_map.mp
  apply sorted
  first | refine List.Pairwise.sublist ?_ ordered | refine List.Pairwise.sublist ordered ?_
  unfold ending
  simp only [List.map_append]
  refine List.Sublist.append (stage_order B t F z p.ℓ 0) ?_
  refine List.Sublist.append (stage_order B t F z p.ℓ 1) ?_
  rw [← List.map_append]
  exact last_order B t F p.ℓ _

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.ending_order
