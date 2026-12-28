import Kernels.FA4SplitContext.MatrixProgressPeer
import Kernels.FA4SplitContext.W15LoaderPath
import Kernels.FA4SplitContext.CorrQueryOrigin
import Kernels.FA4SplitContext.CorrQueryOther
import Kernels.FA4SplitContext.CorrChainScript
import Kernels.FA4SplitContext.CopyClassOrigin
import Kernels.FA4SplitContext.MatrixExact
import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.W15Reached

/-! # The idle loader warp's final election

No matrix commit posts to the query-empty and KV-empty words on idle
tickets. On the query-full word the unmatched expectation is possible
only after all peers have passed the six drain polls. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}
namespace Rest
open Corr.Fix.Overlay
variable {o : Nat}


variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (ht : t.1.val=1) (hw : t.2.2.val/32=14)
  (high : c.tickets c.batch ≤ t.2.1.val)

include F D ht hw high in
theorem path : Corr.Fix.FitsRun H t (Loader.resting c p f t) 239 := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := segment (Loader.idle_loader H ht hw high) run
  exact ⟨_,P,W15.Exact.checked (W15.Loader.resting F D ht hw high P)⟩

include F D ht in
theorem bounded : Bounded t (Loader.resting c p f t) j := by
  intro d y r m o ins lt get hs mem
  have step := W15.before_meet get lt
  have role := (W15.Loader.idle F D ht).locate get
  rw [Nat.zero_add] at role
  have eq := (role.predict hs mem).1
  cases role with
  | plain _ h | pinned _ h => exact (h _ hs _ _ _ mem).elim
  | speaks one _ _ => omega

include F D ht in
theorem ordinal : meetings ((Loader.resting c p f t).take ((Loader.opening c p f t).length+8))=15 := by
  have rank := (W15.Loader.initial (d:=none) F D ht).total
  rw [Nat.zero_add] at rank
  rw [Loader.resting,List.take_append,List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left,W15.meetings_append,rank]
  rfl

private theorem clear :
    Query.Clears ((Loader.resting c p f t).take ((Loader.opening c p f t).length+9)) := by
  have head := (Query.Clears.append.mp
    (Query.Clears.head (c:=c) (p:=p) (f:=f) (t:=t) (b:=0))).1
  rw [Loader.resting,List.take_append,List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left,Query.Clears.append]
  refine ⟨head,?_⟩
  exact Query.Clears.cons.mpr ⟨.load,Query.Clears.cons.mpr ⟨.load,
    Query.Clears.cons.mpr ⟨.wait,Query.Clears.cons.mpr ⟨.wait,
    Query.Clears.cons.mpr ⟨.wait,Query.Clears.cons.mpr ⟨.wait,
    Query.Clears.cons.mpr ⟨.wait,Query.Clears.cons.mpr ⟨.wait,
    Query.Clears.cons.mpr ⟨.meeting,.nil⟩⟩⟩⟩⟩⟩⟩⟩⟩

include F D ht hw high in
theorem rearmed {z : H.E} {act : Ev Location} (mark : Query.Marked H t i z act) :
    Crossed H t 15 := by
  obtain ⟨_,P,ok⟩ := path F D ht hw high
  obtain ⟨r,hr,want⟩ := mark.need
  obtain ⟨k,y,pt,get,shape⟩ := Combine.at_point P (ok.seen mark.ev) hr (by
    rintro rfl;simp [Query.Wanted] at want)
  have lt : (Loader.opening c p f t).length+8 < k := by
    by_contra! back
    exact clear (t:=t) (c:=c) (p:=p) (f:=f) y (List.mem_of_getElem? (by
      rw [List.getElem?_take_of_lt (by omega : k < (Loader.opening c p f t).length+9)]
      exact get)) shape want
  rw [←ordinal F D ht]
  refine crossed (pc:=1354) (g:=fun _ => 0) ht mark.ev pt lt ?_
  rw [Loader.resting,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

include F D G R in
theorem no_matrix {e : H.E} (high : c.tickets c.batch ≤ x)
    (lo : 16≤o) (hi : o<96) (mid : o<32 ∨ 64≤o) (al : o%8=0)
    (sender : Low.Sender H x o e) : False := by
  rcases Loader.all_regions F D G R lo hi al sender with
    ⟨_,_,_⟩|⟨_,u,i,q,v,hu,hx,w,source⟩
  · omega
  obtain ⟨xs,st,n,P,ok,⟨_,rfl⟩|⟨d,hd,_,live,_⟩⟩ :=
    Matrix.visible F D G R hu w (Matrix.handles F _)
  · obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.checked.seen source.issuer) source.source (by simp)
    have silent := Corr.Fix.Guard.rest _ (List.mem_of_getElem? get) shape
    contradiction
  exact (live.trans_le (c.tickets_mono hd)).not_ge (high.trans_eq hx.symm)

end Rest
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Rest.rearmed
