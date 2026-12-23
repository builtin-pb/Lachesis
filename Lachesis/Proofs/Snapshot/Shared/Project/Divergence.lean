import Proofs.Snapshot.Shared.Project.Frontier

/-!
# Compare the offers at a first disagreement

Consider only failures beginning at a specified meeting ordinal.
A lane that offers an input at the ordinal of the first failure has
not failed at any earlier meeting of this region. This remains true
when the execution includes effects issued after undefined steps.
-/

namespace Lachesis.Project.Trace
open Warp Flow Front

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {m i j k : Nat}

def issuedCount (x : Trace e rs) (i : Nat) :=
  (x.st i).meets + (x.st i).fault.toNat

theorem counts [DecidableEq L] (le : i ≤ j) (live : j ≤ rs.length) :
    x.issuedCount i ≤ x.issuedCount j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j ge ih =>
    apply (ih (by omega)).trans
    rcases x.step (List.getElem?_eq_getElem (show j < rs.length from live)) with ok|⟨_,_,past⟩
    · simpa only [issuedCount,(stepFacts ok).1,Bool.toNat_false,Nat.add_zero] using (valid_meets ok).1
    rw [issuedCount,issuedCount,past.1]
    simp [TState.clearFault]

def Prior (x : Trace e rs) (m i : Nat) : Prop :=
  ∀ ⦃j⦄, j < i → m ≤ (x.st j).meets → (x.st (j+1)).fault = false

def Predicts (x : Trace e rs) (m : Nat) (A : Nat → Offer → Prop)
    (required : Nat → Prop := fun _ => True) : Prop :=
  ∀ ⦃i r o ins⦄, rs[i]? = some r → m ≤ (x.st i).meets → x.Prior m i →
    MeetR r (e.meet (x.st i).meets) o ins → required ((x.st i).meets - m) →
    A ((x.st i).meets - m) o ∧
      ((∀ msg ys, MeetR r (e.meet (x.st i).meets) msg ys →
        ∀ l o, ys l = some o → A ((x.st i).meets - m) o) → (x.st (i+1)).fault = false)

theorem failed [DecidableEq L] {r : StepOut L} (row : rs[i]? = some r)
    (bad : (x.st (i+1)).fault = true) :
    (x.st (i+1)).meets = (x.st i).meets ∧
      ∃ o ins, MeetR r (e.meet (x.st i).meets) o ins := by
  rcases x.step row with v|⟨_,_,past⟩
  · obtain ⟨_,_,_,_,_,_,msg,_⟩ := step_fault v bad
    exact ⟨fault_meets v bad,_,_,msg⟩
  rw [past.1] at bad
  contradiction

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {u w : Nat} {A : Nat → Offer → Prop}

theorem alignedAt {required : Nat → Prop}
    (down : ∀ {i j}, i ≤ j → required j → required i) {X : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
    (met : (ℓ.prog d).Met runs)
    (prediction : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val/32 = w →
      (X y).Predicts m A required)
    (cta : t.1.val = u) (warp : t.2.val/32 = w) (lt : k < (runs t).length)
    (lo : m ≤ ((X t).st k).meets) (need : required (((X t).st k).meets - m)) :
    ((X t).st (k+1)).fault = false := by
  classical
  by_contra! fault
  simp only [Bool.not_eq_false] at fault
  let Bad (n : Nat) := ∃ y : Fin ℓ.nctas × Fin ℓ.nthreads,
    y.1.val = u ∧ y.2.val/32 = w ∧ ∃ j < (runs y).length, m ≤ n ∧
      ((X y).st j).meets = n ∧ ((X y).st (j+1)).fault = true
  have any : ∃ n, Bad n := ⟨_,t,cta,warp,k,lt,lo,rfl,fault⟩
  let n := Nat.find any
  have first : n ≤ ((X t).st k).meets := Nat.find_min' any ⟨t,cta,warp,k,lt,lo,rfl,fault⟩
  have focus := down (Nat.sub_le_sub_right first m) need
  have before (y : Fin ℓ.nctas × Fin ℓ.nthreads) (cy : y.1.val = u) (wy : y.2.val/32 = w)
      (j) (r : j < (runs y).length) (clock : (X y).issuedCount j = n) :
      (X y).Prior m j := by
    intro b lb mb
    by_contra! bad
    simp only [Bool.not_eq_false] at bad
    have used := counts (x := X y) (i := b+1) lb r.le
    have step := (failed (x := X y) (List.getElem?_eq_getElem (lb.trans r)) bad).1
    rw [clock,issuedCount,step,bad,Bool.toNat_true] at used
    exact Nat.find_min any used ⟨y,cy,wy,b,lb.trans r,mb,rfl,bad⟩
  obtain ⟨y,cy,wy,j,r,lower,num,bad⟩ := (show Bad n from Nat.find_spec any)
  have row := List.getElem?_eq_getElem r
  obtain ⟨_,o,ins,k',b,src⟩ := failed (x := X y) row bad
  have clean : ((X y).st j).fault = false := by
    rcases (X y).step row with v|⟨_,_,later⟩
    · exact (stepFacts v).1
    rw [later.1] at bad
    contradiction
  have pred := prediction y cy wy row (num.symm ▸ lower)
    (before y cy wy j r (by simp only [issuedCount,clean,Bool.toNat_false,Nat.add_zero]; exact num))
    (show MeetR _ _ o ins from ⟨k',b,src⟩) (by rw [num]; exact focus)
  refine Bool.noConfusion (bad.symm.trans (pred.2 ?_))
  intro msg ys meet l o' member
  obtain ⟨k₀,b₀,real⟩ := meet
  have named : ownAt runs y j k₀ b₀ =
      some (.meet (.meet u w n) msg ys) := by
    rw [ownAt,row,Option.bind_some,← cy,← wy,← num]
    exact real
  obtain ⟨z,f,q,p,s,sent,_⟩ := (met _ _ _ _ _ _ _ named l o').mp member
  obtain ⟨rec,atF,supply⟩ := Option.bind_eq_some_iff.mp sent
  rcases (X z).step atF with v|⟨_,empty,_⟩
  · have meet : MeetR rec (.meet u w n) o' s := ⟨q,p,supply⟩
    have eq := ((valid_meets v).2 _ _ _ meet).1
    obtain ⟨cz,wz,nz⟩ := Loc.meet.inj eq
    have pos := (List.getElem?_eq_some_iff.mp atF).choose
    have h := (prediction z cz.symm wz.symm atF (nz ▸ lower)
      (before z cz.symm wz.symm f pos (by simp [issuedCount,(stepFacts v).1,nz]))
      (show MeetR rec (((ℓ.prog d).env z).meet ((X z).st f).meets) o' s by rw [← eq]; exact meet)
      (by rw [← nz]; exact focus)).1
    rwa [num,nz]
  simp [empty] at supply

theorem aligned {X : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
    (met : (ℓ.prog d).Met runs)
    (prediction : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val/32 = w →
      (X y).Predicts m A)
    (cta : t.1.val = u) (warp : t.2.val/32 = w) (live : i ≤ (runs t).length) :
    (X t).Prior m i :=
  fun _ lt lo => alignedAt (fun _ _ => trivial) met prediction cta warp (lt.trans_le live) lo trivial

end Lachesis.Project.Trace
