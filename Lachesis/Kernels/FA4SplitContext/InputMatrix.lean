import Kernels.FA4SplitContext.InputAllocator
import Kernels.FA4SplitContext.InputSoft

/-! # All forward matrix roles, including padding CTAs -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Matrix
variable {k : Nat} {winner : Fin 32}

theorem matrixInputs : Range c p t (Matrix.inputs (S.prog.env t) (words c p.ℓ) c) := by
  unfold Matrix.inputs fetch Matrix.countRead
  refine append.mpr ⟨?_,cons.mpr ⟨meeting,?_⟩⟩
  · split
    · exact cons.mpr ⟨header (by simp) (by change _ ≤ 4*(c.batch+1); omega),nil⟩
    exact nil
  split
  · exact cons.mpr ⟨header (by simp) (by change _ ≤ 4*c.batch; omega),nil⟩
  exact nil

theorem matrixEnter (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Matrix.opening c p t) := by
  simp only [Matrix.opening,Matrix.acquire,Matrix.scan,cons,append,nil,start,args,prologue,
    init,block,adjust,meeting,p17 H ht,request H ht,named,smem,matrixInputs,p16 H ht,
    Input.rounds,true_and]

theorem matrixIdle (H : History c S p f a) (ht : t.1.val=1) :
    Range c p t (Matrix.resting c p t) := by
  simp only [Matrix.resting,append,cons,matrixEnter H ht,p17 H ht,returned,true_and]

theorem multiplyIssue {op A B} : Range c p t (Matrix.only (S.prog.env t) winner
    (multiply pc i op A B)) := by
  unfold Matrix.only
  split
  · refine cons.mpr ⟨?_,nil⟩
    rintro _ _ ⟨_,_,_,_,rfl⟩ x mem _
    simp at mem
  exact nil

theorem commitIssue : Range c p t (give (S.prog.env t) winner pc i o) := by
  refine cons.mpr ⟨meeting,?_⟩
  unfold Matrix.only
  split
  · refine cons.mpr ⟨?_,nil⟩
    rintro _ _ ⟨_,rfl⟩ x mem _
    simp at mem
  exact nil

theorem scoresIssue : Range c p t (scores (S.prog.env t) winner pc i u k) := by
  refine cons.mpr ⟨meeting,cons.mpr ⟨fence,?_⟩⟩
  intro y hy
  obtain ⟨d,_,get⟩ := List.mem_flatMap.mp hy
  exact multiplyIssue y get

theorem sumsIssue : Range c p t (sums (S.prog.env t) winner pc i u k b j) := by
  simp only [Matrix.sums,Matrix.sum,append,cons,nil,multiplyIssue,meeting,fence,test,true_and]

theorem cycle : Range c p t (Matrix.rounds (S.prog.env t) winner i k j n) := by
  induction n generalizing k j with
  | zero =>
    simp only [Matrix.rounds,lastPair,append,cons,nil,meeting,fence,test,
      commitIssue,sumsIssue,true_and]
  | succ n ih =>
    simp only [Matrix.rounds,lower,upper,append,cons,nil,meeting,fence,test,
      commitIssue,scoresIssue,sumsIssue,ih,true_and]

theorem matrixVisit : Range c p t (Matrix.visit (S.prog.env t) winner i b k n) := by
  simp only [Matrix.visit,initialScores,nextScores,append,cons,nil,meeting,test,
    scoresIssue,commitIssue,cycle,true_and]

theorem matrixActive (H : History c S p f a) (ht : t.1.val=1) (hb : b<c.batch) :
    Range c p t (Matrix.working c p f t b) := by
  unfold Matrix.working Matrix.choices Matrix.prior
  split <;> simp only [Matrix.offsets,Matrix.pickup,append,cons,nil,matrixEnter H ht,
    p17 H ht,p18 H ht,meeting,keys hb.le,keys hb,matrixVisit,test,two,post,returned,true_and]

end Lachesis.FA4SplitContext.Tile.Input
