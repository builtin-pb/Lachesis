import Kernels.GemmFp4.FillBefore

/-! # A loader waits for the last use of its tile -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u k n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include a h hr hx ad named inj cover in
theorem Fill.freed (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (lt : N < turns ℓ (pair t) * steps ℓ) (stage : N' % 5 = N % 5) (less : N' < N) :
    ∃ t' m' r' e j w b sc odd y z, Did runs t' (inStep ℓ N' 602) m' r' ∧ Lead t' (wins ℓ t') ∧ pair t' = pair t ∧
      X.ev j = .own t' (t',m') 0 (.issue .commit) ∧ X.ev e = .unit j (.signal (bytes t.1.val (empty' (N % 5)) 8) (.mb 1 0) z) ∧
      (X.MorallyStrong e w → X.Obs e w) ∧
      X.ev w = .own t (t,b) 1 (.acc ⟨bytes t.1.val (empty' (N % 5)) 8,.read (.strong .acquire sc) (.wait (.parity odd)) y⟩) ∧ X.po w i := by
  have own := own_eq t; have pl := h.pair_lt t; have rl := rank_lt t; have five := Nat.div_add_mod N 5
  obtain ⟨_,D⟩ := F.did
  have late : 226 < q := (by decide : ∀ q ∈ ships, 226 < q) q F.ship
  have made : Made t (wins ℓ t) (inStep ℓ N 226) :=
    (calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩
  obtain ⟨b,rb,ltb,A⟩ := D.prior a h hr hx ad made (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨w,_,sc,y,wait,ev,acq,_⟩ := A.hears h hx (name := name) (b := .empty t.1.val (N%5)) (k := N/5) ⟨by omega,by omega⟩
    ⟨w5,rfl,.inl ⟨by rw [five]; exact lt,by rw [five]⟩⟩
  obtain rfl := acq (by decide : 226 ∈ heeds)
  obtain ⟨t',p',ref,m',r',e,pay,D',ne,path⟩ := handed a h hr hx ad named inj (z := (0,602)) (k := N'/5)
    wait (by omega) (by simp [due])
  obtain ⟨w4,r0,same,rfl,rfl⟩ := pay
  have same : pair t' = pair t := by omega
  rw [← stage,Nat.div_add_mod] at D'
  have win := D'.won (by decide : 602 ∈ single)
  obtain ⟨sg,j,v,ns,_,issue,sig⟩ := D'.commits h named cover commit_call
    (by unfold empty'; omega) (by unfold empty'; omega) (show t.1.val % 2 < 2 by omega)
  have eq : sg = e := inj (ns.trans ne.symm)
  subst sg
  rw [show 2 * pair t' + t.1.val % 2 = t.1.val by omega,stage] at sig
  exact ⟨t',m',r',e,j,w,b,sc,_,y,v,D',⟨w4,r0,win⟩,same,issue,sig,path,ev,hx.upTo.order ev F.issue (.inl ltb)⟩

end Lachesis.GemmFp4
