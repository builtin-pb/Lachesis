import Kernels.GemmFp4.BaseStore
/-! # A load of the address observes the allocating lane's store -/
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

  {o : Nat} (lo : 104 ≤ o) (hi : o < 108)

include h in
theorem Did.address (d : Did runs t p m r) (line : p.pc = 367 ∨ p.pc = 650) :
    ∃ v, r.own = [[.acc ⟨bytes t.1 hand 4,.read .weak .ret v⟩]] := by
  obtain ⟨s,z,run⟩ := d.took
  obtain ⟨dst,call⟩ : ∃ dst, callAt t p (data s) =
      .ld .weak (.sp .shared) 4 [dst] (.imm (place (rank t) hand)) := by
    rcases line with e|e <;> rw [callAt,e]
    · exact ⟨332,rfl⟩
    exact ⟨595,rfl⟩
  rw [call] at run
  obtain ⟨told,pick,step⟩ := run
  have elem : ((ℓ.prog text.program).env t).elems (.sp .shared) 4 1 (place (rank t) hand) =
      some [bytes t.1 hand 4] :=
    h.elems (w := 4) (m := 1) (o := hand) .own (by decide) (by decide) (by decide) (by decide)
  obtain ⟨er,_⟩ := Instr.step_ld step elem
  exact ⟨told.own 0,by rw [er];rfl⟩

include a h hr hx ad lo hi
theorem base_read {q} {b : Access Loc Empty .thread} (ev : X.ev e = .own t q k (.acc b))
    (read : ¬X.Writes e) (mem : X.In e (octet u o))
    (wr : X.Writes w) (real : ¬X.IsInit w) (here : X.In w (octet u o)) :
    X.Cause w e := by
  obtain ⟨nm,inj,_,key,_⟩ := id hx
  obtain ⟨m,j,p,r,rfl,_,d,hit,site⟩ := direct_call a h hr hx ad key ev (buffer_soft lo) mem
  have hw : b.op.writes = false := by simpa [Writes,acc?,ev,writes_mapR] using read
  rw [hw] at site
  rcases site with ⟨outer,_⟩|⟨o',loc,addr|⟨_,bad,_⟩⟩
  · exact outer.elim
  swap
  · cases bad
  have line : p.pc = 367 ∨ p.pc = 650 := addr.2.2
  obtain ⟨v,access⟩ := d.address h line
  rw [access] at hit
  rcases k with _|k <;> rcases j with _|j <;> simp at hit
  subst b
  obtain ⟨s,run,quiet,pc⟩ := d.before_state a h hr hx ad
  have order := ordered h (Window.full hx) ad (participants h a hr.issued (Window.full hx) ad)
  obtain ⟨f,s',n,i,x,put,path⟩ := order t m s run quiet (by rwa [pc]) e v ev
  have written : X.Writes f := by rw [Writes,acc?,put];rfl
  have at_ : X.In f (octet u o) := by rw [Exec.In,fp,put];simpa [Exec.In,fp,ev,Ev.fp] using mem
  obtain rfl := base_unique a h hr hx ad key inj lo hi wr real here written (not_init_own put) at_
  exact ad.base_cause path (proxy_own put) (proxy_own ev)

end Lachesis.GemmFp4
