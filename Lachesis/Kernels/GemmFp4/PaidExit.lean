import Kernels.GemmFp4.Awaited
/-! # A phase contribution precedes the exit of a lane at its destination -/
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
include a h hr hx ad named inj

theorem saw {b : Word} {j k : Nat}
    (ar : (ledger (fun t => (runs t).length) X name).arr b n j e)
    (wait : (ledger (fun t => (runs t).length) X name).wait b k f)
    (lt : n < k) : X.Before e f ∧ (X.MorallyStrong e f → X.Obs e f) := by
  obtain ⟨_,_,due,rfl,_⟩ := id ar
  have rules := (Window.full hx).rules a h hr ad named inj (fun _ => le_rfl)
  obtain ⟨e',ar',path⟩ := ((rules.good ad f).wait wait).reached n lt _ (Word.position_lt due)
  obtain rfl := ledger_unique inj ar ar'
  exact path

include done in
theorem paid_exit {b : Word} {j : Nat}
    (ar : (ledger (fun t => (runs t).length) X name).arr b n j e) :
    ∃ f, X.IsExit f ∧ X.ctaOf f = b.home ∧ X.Before e f := by
  obtain ⟨real,s,due,eq,t,m,c,r,le,slot,op,pay,_⟩ := id ar
  obtain ⟨t',p',n',ask,lt,made⟩ := Pays.awaited h real due pay
    (show Made t (wins ℓ t) c.spot from ⟨_,List.mem_of_getElem? slot,op,rfl⟩)
  obtain ⟨k,d,r',s',v,past,at_,active,dp,row,_,took⟩ := complete_call a h hr hx ad done (made (wins ℓ t'))
  obtain ⟨o,sc,x,y,shape,_⟩ := ask.record h real took
  obtain ⟨q,ev⟩ := hx.own_event (t:=t') (i:=k) (k:=1) (j:=0)
    (x := .acc ⟨b.fp,.read (.strong o sc) (.wait (.parity (n' % 2 == 0))) y⟩)
    (by rw [ownAt,row,Option.bind_some,shape];rfl)
  have wait : (ledger (fun t => (runs t).length) X name).wait b n' q :=
    ⟨real,t',k,d,past.le,at_,active,by rwa [dp],o,sc,y,ev⟩
  obtain ⟨before,_⟩ := saw a h hr hx ad named inj ar wait lt
  obtain ⟨⟨_,_,_,_,call,_⟩,home,_⟩ := asked (x := fun _ => 0) real ask
  rw [home]
  exact waits_before_exit a h hr hx ad done at_ active
    (fun no => by rw [dp] at no; rw [callAt,no] at call; cases call) ev
    (.inl (by rw [blocks,acc?,ev];rfl)) before

end Lachesis.GemmFp4
