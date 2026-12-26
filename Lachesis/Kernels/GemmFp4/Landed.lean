import Kernels.GemmFp4.Committed
/-! # Every cross-block load finishes in time for its consumer -/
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

include a h hr hx ad

theorem Did.gated (d : Did runs t (inStep ℓ N q) m r) (late : 464 < q)
    (lead : Lead t (wins ℓ t)) (lt : N < turns ℓ (pair t) * steps ℓ) :
    ∃ j r' w y, j < m ∧ Did runs t (inStep ℓ N 464) j r' ∧
      X.ev w = .own t (t,j) 1 (.acc ⟨(Word.full (pair t) (N%5)).fp,.read (.strong .acquire .cta)
        (.wait (.parity (((N/5+1) % 2) == 0))) y⟩) := by
  obtain ⟨w4,r0,_⟩ := lead
  have made : Made t (wins ℓ t) (inStep ℓ N 464) :=
    (calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w4,r0]⟩
  obtain ⟨j,r',jm,d'⟩ := d.prior a h hr hx ad made (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨s,z,run⟩ := d'.took
  change Flow.Took _ _ (GemmFp4.wait .acquire .cta 429 (place (rank t)
    (full' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5))) ((N / steps ℓ * steps ℓ + N % steps ℓ) / 5 % 2)) _ _ at run
  rw [Nat.mul_comm,Nat.div_add_mod] at run
  obtain ⟨x,y,shape⟩ := wait_steps (h.mbar (t := t) (.own) (by unfold full';omega) (by unfold full';omega)) run
  have bit : (N / 5 % 2 % 2 == 1) = ((N/5+1) % 2 == 0) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; omega
  rw [bit,←home_even r0] at shape
  obtain ⟨w,ev⟩ := hx.own_event (t:=t) (i:=j) (k:=1) (j:=0)
    (x := .acc ⟨(Word.full (pair t) (N%5)).fp,.read (.strong .acquire .cta)
      (.wait (.parity (((N/5+1) % 2) == 0))) y⟩)
    (by rw [ownAt,d'.row,Option.bind_some,shape];rfl)
  exact ⟨j,r',w,y,jm,d',ev⟩

include named inj done in
theorem landed {v : E} (ar : (ledger (fun t => (runs t).length) X name).arr (.full (pair t) (N%5)) (N/5) j v)
    (lt : N < turns ℓ (pair t) * steps ℓ) (near : u / 2 = pair t)
    (comp : X.CompletedBy e v) (one : ¬(X.Reads e ∧ X.Writes e)) :
    ∃ f, X.IsExit f ∧ X.ctaOf f = u ∧ X.Before e f := by
  obtain ⟨s,same,r0,_,win,w4⟩ := lane_of h (h.pair_lt t) (q := 0) (by decide) (w := 4) (by decide)
  have lead : Lead s (wins ℓ s) := ⟨w4,r0,win⟩
  rw [← same] at ar lt near
  obtain ⟨nm,inj',cover,key,_⟩ := id hx
  obtain ⟨m,r,b,g,f,d,ev,sg,exit,home,path⟩ := step_commit a h hr hx ad key inj' done cover lead lt near
  obtain ⟨i,r',w,y,im,d',wait⟩ := d.gated a h hr hx ad (by decide) lead lt
  have real : Word.Real ℓ (.full (pair s) (N%5)) := ⟨h.pair_lt s,by omega⟩
  have ask : Asks ℓ (.full (pair s) (N%5)) (N/5+1) s (inStep ℓ N 464) :=
    ⟨w4,r0,rfl,N/5,rfl,by rw [Nat.div_add_mod]⟩
  have first := (saw a h hr hx ad named inj ar (d'.wait real ask wait) (Nat.lt_succ_self _)).1
  have enabled : X.Before v g := first.tail (.inl (.inl ⟨.inl (by rw [blocks,acc?,wait];rfl),
    hx.upTo.order wait ev (.inl im),.inl (by rw [acq,acc?,wait];rfl)⟩))
  exact ⟨f,exit,home,(completed comp one).trans ((enabled.tail (.inl (.inr (.inl sg)))).trans path)⟩

end Lachesis.GemmFp4
