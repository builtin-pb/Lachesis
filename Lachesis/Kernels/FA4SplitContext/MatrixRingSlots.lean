import Kernels.FA4SplitContext.MatrixRingIndex
import Kernels.FA4SplitContext.MapNoCopy
import Kernels.FA4SplitContext.CorrOverlayPost
import Kernels.FA4SplitContext.CorrHandshake

/-! # Which entries can produce a release to a K,V empty word?

In a regular pair, exactly the value release and the next key release
match. The prologue releases the first key alone and the tail the last
value alone. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
open Loader (NoCopy)
variable {e : Env Reg Location} {x pc u s n j k i d off : Nat}
  {y : Entry Location}

def Returning (x s : Nat) (y : Entry Location) :=
  ∃ m v, y.shape m ⟨[[.issue .commit]],[[.signal (shared x (emptyOff s) 8) (.mb 1 0) v]]⟩

private theorem quiet (silent : NoCopy y) (hit : Returning x s y) : False := by
  obtain ⟨_,_,shape⟩ := hit
  cases silent shape

private theorem product {op a b} (hit : Returning x s (multiply pc x op a b)) : False := by
  obtain ⟨_,_,_,_,_,_,bad⟩ := hit
  cases bad

private theorem match_off (hit : Returning x s (signal pc x off)) : emptyOff s=off := by
  obtain ⟨_,_,_,same⟩ := hit
  have eq := congrArg (fun r : Dispatch.Record => ((r.unit[0]?).bind (·[0]?)).map Access.fp) same
  change some (shared x (emptyOff s) 8)=some (shared x off 8) at eq
  exact Corr.Fix.shared_offset (Option.some.inj eq)

private theorem far (hit : Returning x s (signal pc x off)) (high : off<64 ∨ 96≤off) : False := by
  have := match_off hit
  unfold emptyOff at this
  omega

private theorem found (hit : Returning x s (signal pc x (emptyOff k))) :
    k%4=s%4 := by
  have := match_off hit
  unfold emptyOff at this
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem first
    (get : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0)[i]?=some y)
    (hit : Returning x s y) :
    i=39 ∧ (0:Nat)%4=s%4 := by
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
    | exact (far hit (by decide)).elim
    | exact ⟨rfl,found hit⟩

private theorem regular
    (get : (lower e e.lane x j j ++ upper e e.lane x j j)[i]?=some y)
    (hit : Returning x s y) :
    (i=43 ∧ (2*j+1)%4=s%4) ∨ (i=61 ∧ (2*j+1+1)%4=s%4) := by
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
    | exact (far hit (by decide)).elim
    | exact .inl ⟨rfl,found hit⟩
    | exact .inr ⟨rfl,found hit⟩

private theorem last
    (get : (lastPair e e.lane x j j)[i]?=some y) (hit : Returning x s y) :
    i=34 ∧ (2*j+1)%4=s%4 := by
  have hi : i<35 := by
    have len : (lastPair e e.lane x j j).length=35 := by
      simp only [lastPair,give,sums,only,if_pos rfl]
      rfl
    exact (List.getElem?_eq_some_iff.mp get).1.trans_eq len
  simp only [lastPair,give,sums,only,if_pos rfl,List.cons_append,List.nil_append] at get
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact (quiet NoCopy.meeting hit).elim
    | exact (quiet NoCopy.fence hit).elim
    | exact (quiet NoCopy.wait hit).elim
    | exact (product hit).elim
    | exact (far hit (by decide)).elim
    | exact ⟨rfl,found hit⟩

private theorem chosen_rounds (get : (rounds e e.lane x j j n)[i]?=some y)
    (hit : Returning x s y) :
    ∃ k<2*(j+n+1), k%4=s%4 ∧ 40+62*j+i=giveKV (j+n) k := by
  induction n generalizing i j with
  | zero =>
    rw [rounds] at get
    obtain ⟨rfl,eq⟩ := last get hit
    exact ⟨2*j+1,by omega,eq,by
      simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega⟩
  | succ n ih =>
    rw [rounds] at get
    have len : (lower e e.lane x j j ++ upper e e.lane x j j).length=62 := by
      simp only [lower,upper,give,sums,scores,products,only,if_pos rfl]
      rfl
    rcases lt_or_ge i 62 with lo|hi
    · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
      rcases regular get hit with ⟨rfl,eq⟩|⟨rfl,eq⟩
      · exact ⟨2*j+1,by omega,eq,by
          simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega⟩
      exact ⟨2*j+1+1,by omega,eq,by
        simp only [giveKV,Nat.succ_ne_zero,if_false];split_ifs <;> omega⟩
    rw [List.getElem?_append_right (len.le.trans hi),len] at get
    rw [show 40+62*j+i=40+62*(j+1)+(i-62) by omega,show j+(n+1)=j+1+n by omega]
    exact ih get

theorem return_slot (get : (visit e e.lane x 0 0 n)[i]?=some y) (hit : Returning x s y) :
    ∃ k<2*(n+1), k%4=s%4 ∧ i=giveKV n k := by
  have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
    simp only [initialScores,nextScores,give,scores,products,only,if_pos rfl]
    rfl
  rw [visit] at get
  rcases lt_or_ge i 40 with lo|hi
  · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
    obtain ⟨rfl,eq⟩ := first get hit
    exact ⟨0,by omega,eq,rfl⟩
  rw [List.getElem?_append_right (len.le.trans hi),len] at get
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le hi] using chosen_rounds get hit

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.return_slot
