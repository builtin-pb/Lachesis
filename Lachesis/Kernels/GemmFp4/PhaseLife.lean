import Kernels.GemmFp4.PaidExit
import Kernels.GemmFp4.PhaseOrder
/-! # Remote updates of the barrier array -/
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


theorem remote_not_init {l : Loc} (remote : X.Remote e l) : ¬X.IsInit e := by
  rintro ⟨b,y,ev⟩
  obtain ⟨_,mem,_,ne⟩ := remote
  simp [Exec.In,fp,ev] at mem
  subst l
  exact ne (by rw [originCta,ctaOf,thOf,ev])

include hx in
theorem location_home : X.home = Loc.home := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := hx
  exact eq

include hx in
theorem origin_own {q k x} (ev : X.ev e = .own t q k x) : X.originCta e = t.1.val := by
  rw [originCta,ev]
  exact hx.own_cta ev

include a h hr hx ad done
theorem phase_life {o : Nat} (lo : o < 104) (remote : X.Remote e (octet u o)) :
    X.InLifetime (X.home (octet u o)) e := by
  have hi := remote_not_init remote
  obtain ⟨hm,mem,_,ne⟩ := remote
  rw [location_home hx] at ne ⊢
  change X.originCta e ≠ u at ne
  change X.InLifetime u e
  obtain ⟨nm,one,_,key,_⟩ := id hx
  have win := Window.full hx
  by_cases wr : X.Writes e
  · rcases win.written a h hr ad key lo hi wr mem with ⟨_,q,b,n,_,⟨t,m,c,home,_,_,_,_,pos⟩,_⟩|⟨b,_,k,j,arr⟩
    · cases ev : X.ev e with
      | init => exact (hi ⟨_,_,ev⟩).elim
      | own s r i x =>
        obtain ⟨_,_,_,eq,_⟩ := Prog.own_name key ev
        rw [eq] at pos
        cases pos
        exact (ne ((origin_own hx ev).trans home)).elim
      | unit s y =>
        obtain ⟨_,_,_,_,_,_,eq,_⟩ := Prog.unit_name key ev
        rw [eq] at pos; cases pos
    rw [Exec.In,(win.update a h hr ad key arr).2] at mem
    obtain ⟨rfl,_⟩ := Word.mem_fp.mp mem
    obtain ⟨f,ex,cta,path⟩ := paid_exit a h hr hx ad key one done arr
    refine ⟨?_,f,ex,cta,.inr path⟩
    obtain ⟨real,s,due,_,t,m,c,r,le,slot,op,pay,pos⟩ := arr
    have late := pay.late due
    obtain ⟨o,th,home,early⟩ : ∃ o, X.IsThread o ∧ X.ctaOf o = b.home ∧ X.Before o e := by
      rcases win.paid a h hr ad key real due le slot op pay pos with ⟨_,_,_,ev⟩|⟨g,_,_,ev,unit⟩
      · exact starts_after a h hr hx ad slot late ev (.inl rfl) pay.pair
      exact starts_after a h hr hx ad slot late ev (.inr (by rw [issueOf,unit])) pay.pair
    exact ⟨o,th,home,.inr early⟩
  have obj : X.obj e := by
    rcases phase_access a h hr hx ad lo hi hm mem with obj|⟨_,_,_,_,_,ev⟩
    · exact obj
    exact (wr (by rw [Exec.Writes,acc?,ev];rfl)).elim
  obtain ⟨b,n,t,m,c,real,ask,_,_,_,_,_,read⟩ := win.probe a h hr ad lo mem obj wr
  have home := (asked (x := fun _ => 0) real ask).2.1
  apply (ne _).elim
  rcases read with ev|⟨_,ev⟩ <;> rw [origin_own hx ev,←home] <;>
    exact (Word.mem_fp.mp (by simpa [Exec.In,fp,ev,Ev.fp] using mem : octet u o ∈ b.fp)).1.symm

end Lachesis.GemmFp4
