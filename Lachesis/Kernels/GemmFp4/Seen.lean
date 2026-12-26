import Kernels.GemmFp4.Visits

/-! # Calls visible in an admitted part of a run -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {t : Thread ℓ} {c : Slot} {m : Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {stop : Thread ℓ → Nat}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include a h hr hx ad

theorem Window.touched {l : Loc} {wr : Bool} (le : m ≤ stop t) (row : (runs t)[m]? = some r)
    (touch : Touch r l wr) :
    ∃ c : Slot, (tape t (wins ℓ t))[m]? = some c ∧ c.op.isSome ∧
      ∃ s z, Marked text.program s wr l ∧ s.pc = c.spot.pc ∧ Took Eₜ s (callAt t c.spot (data s)) r z := by
  obtain ⟨s,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨p,end_⟩ := Flow.of_run (x.prior lt.le)
  have len := List.length_take_of_le lt.le
  have ans := (checked_prefix a h hr.issued hx ad t (List.take_prefix _ _) (len.le.trans le) p).1
  have v := x.step row
  rw [← end_] at v
  obtain ⟨c,now,at_⟩ := next_slot h a ans v
  rw [len] at now
  have op : c.op.isSome := by
    cases no : c.op
    · have none' := at_.2
      simp only [no] at none'
      simp [Touch,none'.2 _ _ v] at touch
    rfl
  exact ⟨c,now,op,_,_,touch.source v,at_.1,did_call h a (List.mem_of_getElem? now) op at_ v⟩

theorem Window.passed (lt : m < stop t) (lim : stop t ≤ (runs t).length)
    (hit : (tape t (wins ℓ t))[m]? = some c) (op : c.op.isSome) :
    ∃ r s z, (runs t)[m]? = some r ∧ r.fails = false ∧ Took Eₜ s (callAt t c.spot (data s)) r z := by
  obtain ⟨s,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run (run.take (stop t)).choose_spec
  have len := List.length_take_of_le lim
  have ans := (checked_prefix a h hr.issued hx ad t (List.take_prefix _ _) len.le x).1
  have step := slot_steps h a t (wins ℓ t) x ans
  have below := lt.trans_le len.ge
  obtain ⟨r,row,v,ok,_⟩ := (step _ below.le _ hit).2 below
  have path := follows h a t (wins ℓ t) x
  have site := path.1 m _ hit fun j hj b hb => by
    rw [Nat.zero_add]
    exact (step _ (hj.trans below).le _ hb).2 (hj.trans below)
  rw [Nat.zero_add] at site
  rw [List.getElem?_take_of_lt lt] at row
  exact ⟨r,_,_,row,ok,did_call h a (List.mem_of_getElem? hit) op site v⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.touched
