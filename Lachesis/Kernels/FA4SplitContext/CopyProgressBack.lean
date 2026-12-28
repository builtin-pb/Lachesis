import Kernels.FA4SplitContext.MatrixRingSource

/-! # Q returns in the matrix script
Both are in lastPair, two and four steps after its fence. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress.Back
open Front Flow Prepare Exec Matrix
open Dispatch (Location)
variable {e : Env Reg Location} {x pc off h j u k n i st : Nat} {y : Entry Location}

def Sends (x u : Nat) (y : Entry Location) :=
  ∃ m v, y.shape m ⟨[[.issue .commit]],[[.signal (shared x (16+8*u) 8) (.mb 1 0) v]]⟩

private theorem quiet (silent : NoCopy y) : ¬ Sends x u y := by
  rintro ⟨_,_,shape⟩
  cases silent shape

private theorem wait {fp odd} : ¬ Sends x u (observe pc fp odd) := quiet NoCopy.wait
private theorem meeting {g} : ¬ Sends x u (exchange e pc g) := quiet NoCopy.meeting
private theorem fence {op} : ¬ Sends x u (fenceAt pc op) := quiet NoCopy.fence

private theorem product {op a b} : ¬ Sends x u (multiply pc x op a b) := by
  rintro ⟨_,_,_,_,_,_,bad⟩
  cases bad

private theorem equal (hit : Sends x u (signal pc x off)) : 16+8*u=off := by
  obtain ⟨_,_,_,same⟩ := hit
  have eq := congrArg (fun r : Dispatch.Record => ((r.unit[0]?).bind (·[0]?)).map Access.fp) same
  change some (shared x (16+8*u) 8)=some (shared x off 8) at eq
  exact Corr.Fix.shared_offset (Option.some.inj eq)

private theorem score_list :
    ∀ y ∈ scores e e.lane pc x h st, ¬ Sends x u y := by
  simp only [scores,List.forall_mem_cons,meeting,fence,show (¬False)=True by simp,true_and]
  intro y mem
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp mem
  rw [only,if_pos rfl,List.mem_singleton] at h
  subst y
  exact product

private theorem early (hu : u<2) :
    ∀ y ∈ initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0, ¬ Sends x u y := by
  simp only [initialScores,nextScores,give,only,if_pos rfl,if_true,List.forall_mem_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,show (¬False)=True by simp,true_and,and_true,score_list,
    meeting,wait]
  repeat' first | exact score_list | constructor | (intro h; have := equal h; unfold emptyOff at this; omega) | (intro h; have := equal h; omega)

private theorem middle (hu : u<2) :
    ∀ y ∈ lower e e.lane x j j ++ upper e e.lane x j j, ¬ Sends x u y := by
  simp only [lower,upper,Matrix.sums,give,only,if_pos rfl,if_true,List.forall_mem_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,show (¬False)=True by simp,true_and,and_true,score_list,
    meeting,wait,fence,Matrix.sum,product]
  repeat' first | exact score_list | constructor | (intro h; have := equal h; unfold emptyOff at this; omega) | (intro h; have := equal h; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem last (hu : u<2)
    (get : (lastPair e e.lane x j j)[i]?=some y)
    (hit : Sends x u y) : i=2+2*u := by
  have hi : i<35 := by
    have len : (lastPair e e.lane x j j).length=35 := by
      simp only [lastPair,give,Matrix.sums,only,if_pos rfl]
      rfl
    exact (List.getElem?_eq_some_iff.mp get).1.trans_eq len
  simp only [lastPair,give,Matrix.sums,only,if_pos rfl,List.cons_append,List.nil_append] at get
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact (meeting hit).elim
    | exact (fence hit).elim
    | exact (wait hit).elim
    | exact (product hit).elim
    | have := equal hit; unfold emptyOff at this; omega
    | have := equal hit; omega

private theorem loop (hu : u<2)
    (get : (Matrix.rounds e e.lane x j j n)[i]?=some y)
    (hit : Sends x u y) : i=62*n+(2+2*u) := by
  induction n generalizing i j with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using last hu get hit
  | succ n ih =>
    rw [Matrix.rounds] at get
    have len : (lower e e.lane x j j ++ upper e e.lane x j j).length=62 := by
      simp only [lower,upper,give,Matrix.sums,scores,products,only,if_pos rfl]
      rfl
    rcases lt_or_ge i 62 with lo|hi
    · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
      exact (middle hu _ (List.mem_of_getElem? get) hit).elim
    rw [List.getElem?_append_right (len.le.trans hi),len] at get
    have := ih get
    omega

def at_ (n u : Nat) := 40+62*n+(2+2*u)

theorem index (hu : u<2)
    (get : (visit e e.lane x 0 0 n)[i]?=some y) (hit : Sends x u y) : i=at_ n u := by
  have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
    simp only [initialScores,nextScores,give,scores,products,only,if_pos rfl]
    rfl
  rw [visit] at get
  rcases lt_or_ge i 40 with lo|hi
  · rw [List.getElem?_append_left (lo.trans_eq len.symm)] at get
    exact (early hu _ (List.mem_of_getElem? get) hit).elim
  rw [List.getElem?_append_right (len.le.trans hi),len] at get
  have := loop hu get hit
  unfold at_
  omega

end Lachesis.FA4SplitContext.Tile.Loader.Progress.Back
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Back.index
