import Kernels.GemmFp4.LedgerIndex

/-! # Waits and updates in a prefix -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc}
  {runs : Thread ℓ → List (StepOut Loc)} {w : Word} {n m i : Nat} {t : Thread ℓ} {c : Slot} {p : Spot} {e : E}

theorem Stall.named (C : Stall ℓ) (e : {x // C.D x}) :
    (ℓ.prog text.program).evAt C.runs (C.eventName e) = some ((C.H.ev e).mapE C.eventName) := by
  have eq := C.exec.choose_spec.2.2.1 e.1
  rw [← C.restriction.1 e,Event.mapE_mapE] at eq
  exact eq

theorem ref_row (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    {r : Ref} (key : name e = r.name t i) : ∃ y, (runs t)[i]? = some y := by
  have good := named e
  rw [key] at good
  cases r <;> cases row : (runs t)[i]? <;> first | exact ⟨_,rfl⟩ | simp [Ref.name,Prog.evAt,ownAt,row] at good

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include a h hr hx ad

theorem Window.called {r : StepOut Loc} (le : i ≤ stop t) (row : (runs t)[i]? = some r)
    (slot : (tape t (wins ℓ t))[i]? = some c) (op : c.op.isSome) :
    ∃ s z, Took ((ℓ.prog text.program).env t) s (callAt t c.spot (data s)) r z := by
  obtain ⟨s,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨pre,eq⟩ := Flow.of_run (x.prior lt.le)
  have len := List.length_take_of_le lt.le
  have ans := (checked_prefix a h hr.issued hx ad t (List.take_prefix _ _) (len.le.trans le) pre).1
  have v := x.step row
  rw [← eq] at v
  obtain ⟨d,now,at_⟩ := next_slot h a ans v
  rw [len] at now
  obtain rfl := Option.some.inj (now.symm.trans slot)
  exact ⟨_,_,did_call h a (List.mem_of_getElem? now) op at_ v⟩

theorem Window.waited (limit : ∀ t, stop t ≤ (runs t).length) (real : w.Real ℓ) (ask : Asks ℓ w n t p)
    (made : Made t (wins ℓ t) p) (slot : (tape t (wins ℓ t))[i]? = some c)
    (le : i ≤ stop t) (before : p < c.spot) :
    ∃ q j, (ledger stop X name).wait w n q ∧ j < i ∧
      ∃ o sc y, X.ev q = .own t (t,j) 1 (.acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩) := by
  obtain ⟨d,mem,op,rfl⟩ := made
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have lt := (sorted_index (tape_sorted t _) hit slot).1.mp before
  obtain ⟨r,s,z,row,_,took⟩ := hx.passed h a hr ad (lt.trans_le le) (limit t) hit op
  obtain ⟨o,sc,x,y,shape,_⟩ := ask.record h real took
  obtain ⟨q,ev⟩ := hx.done (k := 1) (j := 0)
    (x := .acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩)
    (lt.trans_le le) (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  exact ⟨q,j,⟨real,t,j,d,lt.le.trans le,hit,op,ask,o,sc,y,ev⟩,lt,o,sc,y,ev⟩

theorem Window.floor (limit : ∀ t, stop t ≤ (runs t).length)
    (wait : (ledger stop X name).wait w (n+2) e) :
    ∃ q, (ledger stop X name).wait w (n+1) q ∧ X.po q e := by
  obtain ⟨real,t,i,c,le,slot,op,ask,o,sc,y,ev⟩ := wait
  obtain ⟨_,earlier,made,lt⟩ := ask.prior h real (show Made t (wins ℓ t) c.spot from ⟨_,List.mem_of_getElem? slot,op,rfl⟩)
  obtain ⟨q,_,test,before,_,_,_,at_⟩ := hx.waited (name := name) a h hr ad limit real earlier made slot le lt
  exact ⟨q,test,hx.events.order at_ ev (.inl before)⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.floor
