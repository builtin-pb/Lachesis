import Kernels.GemmFp4.Receipt
/-! # Each step's commit reports completion to both blocks -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include a h hr hx ad done named inj cover
theorem step_commit (lead : Lead t (wins ℓ t)) (lt : N < turns ℓ (pair t) * steps ℓ)
    (near : u / 2 = pair t) :
    ∃ m r f j w, Did runs t (inStep ℓ N 611) m r ∧ X.ev j = .own t (t,m) 0 (.issue .commit) ∧
      X.issueOf f = some j ∧ X.IsExit w ∧ X.ctaOf w = u ∧ X.Before f w := by
  obtain ⟨w4,r0,win⟩ := lead
  have made : Made t (wins ℓ t) (inStep ℓ N 611) :=
    (calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w4,r0,win]⟩
  obtain ⟨m,r,d⟩ := did a h hr hx ad done made
  obtain ⟨f,j,y,nf,_,ev,sg⟩ := d.commits h named cover commit_call
    (by unfold empty'; omega) (by unfold empty'; omega) (show u % 2 < 2 by omega)
  have real : Word.Real ℓ (.empty u (N%5)) := ⟨by have := h.pair_lt t;omega,by omega⟩
  have pay : Pays ℓ (.empty u (N%5)) (N/5) (0,611) t (inStep ℓ N 611) (.unit (u%2) 0) :=
    ⟨w4,r0,near.symm,by rw [Nat.div_add_mod],rfl⟩
  have ar := d.arr (X := X) (name := name) real (by simp [due]) pay nf
  obtain ⟨w,exit,home,path⟩ := paid_exit a h hr hx ad named inj done ar
  exact ⟨m,r,f,j,w,d,ev,by rw [issueOf,sg],exit,home,path⟩

omit named inj cover in
theorem committed {op : AsyncOp} (lead : Lead t (wins ℓ t)) (lt : N < turns ℓ (pair t) * steps ℓ)
    (near : u / 2 = pair t) (d : Did runs t (inStep ℓ N q) m r) (early : q < 611)
    (issue : X.ev g = .own t (t,m) 0 (.issue op)) (com : op.committed) (unit : X.issueOf e = some g)
    (data : X.obj e = false) (one : ¬(X.Reads e ∧ X.Writes e)) : X.InLifetime u e := by
  obtain ⟨nm,inj,cover,named,_⟩ := id hx
  obtain ⟨m',r',f,j,w,d',ev,sg,exit,home,path⟩ := step_commit a h hr hx ad named inj done cover lead lt near
  have po := hx.upTo.order issue ev (.inl (d.lt d' (step_lt (.inr ⟨rfl,early⟩))))
  have cmp := Issued.reported (a := op) ⟨unit,by rw [asyncOp,issue]⟩ data com po (by rw [asyncOp,ev]) sg
  exact ⟨d.started a h hr hx ad (by earlier) issue unit near,w,exit,home,.inr ((completed cmp one).trans path)⟩

end Lachesis.GemmFp4
