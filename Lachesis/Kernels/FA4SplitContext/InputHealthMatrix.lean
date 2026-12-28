import Kernels.FA4SplitContext.InputHealthSteps

/-! # Accepted allocator, product and commit records -/
namespace Lachesis.FA4SplitContext.Tile.Input.Health
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {e : Env Reg Location} {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Matrix
variable {k : Nat} {winner : Fin 32}

private theorem control {fn : Stages}
    (safe : ∀ s u d rest, fn s u d = some rest → Ev.fail ∉ rest.flatten) :
    Good t (collective e pc i fn) := by
  intro m r sh ok
  obtain ⟨s,u,d,rest,_,_,step,rfl⟩ := collective_done sh ok
  exact .inl (by simp [syncEvs,meetEv,safe s u d rest step])

theorem request : Good t (collective e pc i (grant e j)) := by
  apply control
  intro s u d rest step
  unfold grant at step
  by_cases lead : e.leads = true
  · rw [if_pos lead] at step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,events⟩ := Option.bind_eq_some_iff.mp go
    cases events
    simp [lead]
  rw [if_neg lead] at step
  cases step
  simp [lead]

theorem returned : Checked t (Matrix.close e i) := by
  have a : Good t (collective e 2159 0 (relinquish e i)) := by
    apply control
    intro s u d rest step
    unfold relinquish at step
    rw [← Option.some.inj step]
    split <;> simp
  have b : Good t (collective e 2162 (Nat.pair 512 0) (free e i)) := by
    apply control
    intro s u d rest step
    unfold free at step
    rw [← Option.some.inj step]
    split <;> simp
  simp only [Matrix.close,cons,nil,a,b,named,leave,true_and]

theorem matrixInputs : Checked t (Matrix.inputs e (words c p.ℓ) c) := by
  unfold Matrix.inputs fetch Matrix.countRead
  split_ifs <;> simp only [append,cons,nil,meeting,read,true_and]

theorem matrixEnter : Checked t (Matrix.opening c p t) := by
  simp only [Matrix.opening,Matrix.acquire,Matrix.scan,cons,append,nil,start,args,prologue,
    init,block,adjust,meeting,request,named,read,matrixInputs,Health.rounds,true_and]

theorem matrixIdle : Checked t (Matrix.resting c p t) := by
  simp only [Matrix.resting,append,cons,matrixEnter,read,returned,true_and]

theorem multiplyIssue {op A B} : Checked t (Matrix.only e winner (multiply pc i op A B)) := by
  unfold Matrix.only
  split
  · refine cons.mpr ⟨?_,nil⟩
    rintro _ _ ⟨_,_,_,_,rfl⟩ _
    exact .inl (by simp)
  exact nil

theorem commitIssue : Checked t (give e winner pc i o) := by
  refine cons.mpr ⟨meeting,?_⟩
  unfold Matrix.only
  split
  · refine cons.mpr ⟨?_,nil⟩
    rintro _ _ ⟨_,rfl⟩ _
    exact .inl (by simp)
  exact nil

theorem scoresIssue : Checked t (scores e winner pc i u k) := by
  refine cons.mpr ⟨meeting,cons.mpr ⟨fence,?_⟩⟩
  intro y hy
  obtain ⟨d,_,get⟩ := List.mem_flatMap.mp hy
  exact multiplyIssue y get

theorem sumsIssue : Checked t (sums e winner pc i u k b j) := by
  simp only [Matrix.sums,Matrix.sum,append,cons,nil,multiplyIssue,meeting,fence,test,true_and]

theorem cycle : Checked t (Matrix.rounds e winner i k j n) := by
  induction n generalizing k j with
  | zero =>
    simp only [Matrix.rounds,lastPair,append,cons,nil,meeting,fence,test,
      commitIssue,sumsIssue,true_and]
  | succ n ih =>
    simp only [Matrix.rounds,lower,upper,append,cons,nil,meeting,fence,test,
      commitIssue,scoresIssue,sumsIssue,ih,true_and]

theorem matrixVisit : Checked t (Matrix.visit e winner i b k n) := by
  simp only [Matrix.visit,initialScores,nextScores,append,cons,nil,meeting,test,
    scoresIssue,commitIssue,cycle,true_and]

theorem matrixActive : Checked t (Matrix.working c p f t b) := by
  unfold Matrix.working Matrix.choices Matrix.prior
  split <;> simp only [Matrix.offsets,Matrix.pickup,append,cons,nil,matrixEnter,
    read,meeting,matrixVisit,test,two,post,returned,true_and]

end Lachesis.FA4SplitContext.Tile.Input.Health
#print axioms Lachesis.FA4SplitContext.Tile.Input.Health.matrixActive
