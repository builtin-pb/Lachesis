import Kernels.GemmFp4.Life
/-! # Direct data accesses with the line that issued them -/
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

  {l : Loc} {b : Access Loc Empty .thread}

include a h hr hx ad
theorem quiet_row (row : (runs t)[m]? = some r) : r.fails = false :=
  record_cases a h hr hx ad (fun r => r.fails = false) rfl (fun _ _ ok => ok) row

include named in
theorem direct_call {q} (ev : X.ev e = .own t q k (.acc b)) (soft : Soft l) (here : X.In e l) :
    ∃ m j p r, q = (t,m) ∧ name e = .own t m k j ∧ Did runs t p m r ∧
      (r.own[k]?).bind (·[j]?) = some (.acc b) ∧ Direct p.pc t.1.val b.op.writes l := by
  obtain ⟨m,j,rfl,nm,hit⟩ := Prog.own_name named ev
  obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp hit
  have mem : l ∈ b.fp := by simpa [Exec.In,fp,ev,Ev.fp] using here
  obtain ⟨c,slot,act,s,z,_,_,run⟩ := (Window.full hx).touched h a hr ad
    (List.getElem?_eq_some_iff.mp row).1.le row (Touch.own hit mem)
  have d : Did runs t c.spot m r := ⟨row,⟨c,slot,act,rfl⟩,s,z,run⟩
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hit
  have form := owned h d.made run (quiet_row a h hr hx ad row) st
    (List.mem_of_getElem? hs) b (List.mem_of_getElem? hb)
  exact ⟨m,j,_,r,rfl,nm,d,hit,direct_at form soft mem⟩

theorem Did.before_state (d : Did runs t p m r) :
    ∃ s : Flow.State, Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start
      ((runs t).take m) s ∧ (∀ u ∈ (runs t).take m, u.fails = false) ∧ s.pc = p.pc := by
  obtain ⟨c,hc,_,rfl⟩ := d.slot
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp d.row).1
  have ans := (checked_prefix a h hr.issued (Window.full hx) ad t (List.prefix_refl _) le_rfl x).1
  have step := slot_steps h a t (wins ℓ t) x ans
  have at_ := (follows h a t (wins ℓ t) x).1 m c hc fun i hi b hb => by
    rw [Nat.zero_add]; exact (step i (hi.trans lt).le b hb).2 (hi.trans lt)
  rw [Nat.zero_add] at at_
  refine ⟨_,x.prior lt.le,?_,at_.1⟩
  intro u hu
  obtain ⟨j,row⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hu)
  exact quiet_row a h hr hx ad row

end Lachesis.GemmFp4
