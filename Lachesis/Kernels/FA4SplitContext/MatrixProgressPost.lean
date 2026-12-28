import Kernels.FA4SplitContext.MatrixRingSource
import Kernels.FA4SplitContext.MatrixProgressSupply

/-! # Every mark counted by the score ordinal comes from a designated post -/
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
open Loader (NoCopy)
namespace Posts

def Counts (x h : Nat) (y : Entry Location) :=
  ∃ m r, y.shape m r ∧ Soft.Feed.commits (shared x (96+8*h) 8) r=true

private theorem quiet (silent : NoCopy y) (hit : Counts x h y) : False := by
  obtain ⟨_,_,sh,yes⟩ := hit
  simp [Soft.Feed.commits,silent sh] at yes

private theorem product {op a b} (hit : Counts x h (multiply pc x op a b)) : False := by
  obtain ⟨_,_,⟨_,_,_,_,rfl⟩,yes⟩ := hit
  cases yes

private theorem equal (hit : Counts x h (signal pc x off)) : off=96+8*h := by
  obtain ⟨_,_,⟨_,rfl⟩,yes⟩ := hit
  simp [Soft.Feed.commits,Access.signal] at yes
  exact Corr.Fix.shared_offset yes

private theorem away (hit : Counts x h (signal pc x (emptyOff k))) : False := by
  have := equal hit
  unfold emptyOff at this
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem first
    (get : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0)[i]?=some y)
    (hit : Counts x h y) : i=Index.post h 0 := by
  have hi : i<40 := by
    have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
      simp only [initialScores,nextScores,give,scores,products,only,if_pos rfl]
      rfl
    exact (List.getElem?_eq_some_iff.mp get).1.trans_eq len
  simp only [initialScores,nextScores,give,scores,products,
    List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
    List.cons_append,List.nil_append] at get
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact (quiet NoCopy.meeting hit).elim
    | exact (quiet NoCopy.fence hit).elim
    | exact (quiet NoCopy.wait hit).elim
    | exact (product hit).elim
    | exact (away hit).elim
    | have := equal hit;rw [Index.post,Index.q,if_pos rfl];omega

private theorem regular
    (get : (lower e e.lane x j j ++ upper e e.lane x j j)[i]?=some y)
    (hit : Counts x h y) : 40+62*j+i=Index.post h (j+1) := by
  have hi : i<62 := by
    have len : (lower e e.lane x j j ++ upper e e.lane x j j).length=62 := by
      simp only [lower,upper,give,sums,scores,products,only,if_pos rfl]
      rfl
    exact (List.getElem?_eq_some_iff.mp get).1.trans_eq len
  simp only [lower,upper,give,sums,scores,products,
    List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
    List.cons_append,List.nil_append] at get
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact (quiet NoCopy.meeting hit).elim
    | exact (quiet NoCopy.fence hit).elim
    | exact (quiet NoCopy.wait hit).elim
    | exact (product hit).elim
    | exact (away hit).elim
    | have := equal hit;rw [Index.post,Index.q,if_neg (by omega)];omega

private theorem last (hh : h<2)
    (get : (lastPair e e.lane x j j)[i]?=some y) (hit : Counts x h y) : False := by
  have hi : i<35 := by
    have len : (lastPair e e.lane x j j).length=35 := by
      simp only [lastPair,give,sums,only,if_pos rfl]
      rfl
    exact (List.getElem?_eq_some_iff.mp get).1.trans_eq len
  simp only [lastPair,give,sums,only,if_pos rfl,List.cons_append,List.nil_append] at get
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact quiet NoCopy.meeting hit
    | exact quiet NoCopy.fence hit
    | exact quiet NoCopy.wait hit
    | exact product hit
    | exact away hit
    | have := equal hit;omega

private theorem loop (hh : h<2) (get : (rounds e e.lane x j j n)[i]?=some y)
    (hit : Counts x h y) : ∃ k≤j+n, 40+62*j+i=Index.post h k := by
  induction n generalizing i j with
  | zero => exact (last hh get hit).elim
  | succ n ih =>
    rw [rounds] at get
    have len : (lower e e.lane x j j ++ upper e e.lane x j j).length=62 := by
      simp only [lower,upper,give,sums,scores,products,only,if_pos rfl]
      rfl
    rcases lt_or_ge i 62 with lo|hi
    · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
      exact ⟨j+1,by omega,regular get hit⟩
    rw [List.getElem?_append_right (len.le.trans hi),len] at get
    rw [show 40+62*j+i=40+62*(j+1)+(i-62) by omega,show j+(n+1)=j+1+n by omega]
    exact ih get

theorem origin (hh : h<2) (get : (visit e e.lane x 0 0 n)[i]?=some y) (hit : Counts x h y) :
    ∃ k≤n, i=Index.post h k := by
  have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
    simp only [initialScores,nextScores,give,scores,products,only,if_pos rfl]
    rfl
  rw [visit] at get
  rcases lt_or_ge i 40 with lo|hi
  · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
    exact ⟨0,Nat.zero_le _,first get hit⟩
  rw [List.getElem?_append_right (len.le.trans hi),len] at get
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le hi] using loop hh get hit

end Posts
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Posts.origin
