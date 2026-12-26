import Tests.PairRoom.Source
import Proofs.Kit.Flow.Tape
import Proofs.Exist.Theorem
import Proofs.Kit.FaultReach

/-!
# The four threads of the paired allocation test

The only choices affecting a thread's next state are the meeting
checks. All four warps have one lane, lane zero. By Met that lane
sees its own offer and no other. We can therefore compute the states
once and use them for every run of the program.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

variable {t : Fin 4} {i : Nat} {l : Line} {runs : Fin 4 → List (StepOut Loc)}

private theorem own_offer (hr : test.core.Runs runs) {k j m o ins}
    (at_ : ownAt runs t i k j = some (.meet m o ins)) {p : Offer → Bool} (good : p o = true) :
    ins.all p = true := by
  have lanes : ∀ u : Fin 4, (test.core.env u).lane = 0 := by cases test <;> native_decide
  have here : ins 0 = some o := (hr.2.1 _ _ _ _ _ _ _ at_ 0 o).2
    ⟨t,i,k,j,ins,at_,lanes t⟩
  apply List.all_eq_true.mpr
  intro q _
  cases h : ins q with
  | none => rfl
  | some x =>
    obtain ⟨u,_,_,_,_,_,eq⟩ := (hr.2.1 _ _ _ _ _ _ _ at_ q x).1 h
    obtain rfl := (lanes u).symm.trans eq
    cases Option.some.inj (h.symm.trans here)
    exact good

/-- No line of a run is rejected: its meeting's checks ask about its own offer alone. -/
theorem accepted (hr : test.core.Runs runs) {r : StepOut Loc} {s : TState Reg}
    (at_ : (runs t)[i]? = some r) : ¬Rejected (test.core.env t) s r := by
  rintro ⟨x,ins,bad,rfl⟩
  have offer : ownAt runs t i 0 0 = some (.meet ((test.core.env t).meet full s.meets) ⟨s.pc,x⟩ ins) := by
    simp [ownAt,at_,meetEv]
  have site : MeetOk s ins := own_offer hr offer (by simp)
  have arg : ArgOk x ins := own_offer hr offer (by simp)
  simp [site,arg] at bad

/-- The state before a line. -/
def before (test : Sample) (t : Fin 4) (i : Nat) :=
  ((test.script t).take i).foldl (fun s l => l.next (test.core.env t) s) (test.core.env t).start

private def succeeds (test : Sample) (t : Fin 4) (i : Nat) : Bool :=
  let env := test.core.env t
  let s := before test t i
  if let some l := (test.script t)[i]? then
    s.pc == env.entry + i && s.clu == (if t.val % 2 = 0 then min i 2 + min (i-4) 2 + min (i-7) 2 else min i 4 + min (i-5) 2) &&
      (step env s .all .all none l.instr).isSome
  else true

private theorem steps (test : Sample) : ∀ t : Fin 4, (test.script t).length ≤ 10 ∧
    (∀ i : Fin 10, succeeds test t i.val = true) ∧
    (before test t (test.script t).length).pc = (test.core.env t).code.length := by cases test <;> native_decide

theorem at_line (h : (test.script t)[i]? = some l) :
    (before test t i).pc = (test.core.env t).entry + i ∧
    (before test t i).clu = (if t.val % 2 = 0 then min i 2 + min (i-4) 2 + min (i-7) 2 else min i 4 + min (i-5) 2) ∧
    (∃ out, step (test.core.env t) (before test t i) .all .all none l.instr = some out) ∧
    before test t (i+1) = l.next (test.core.env t) (before test t i) := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have ok := (steps test t).2.1 ⟨i,lt.trans_le (steps test t).1⟩
  simp only [succeeds,h,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨pc,round⟩,ok⟩ := ok
  exact ⟨pc,round,Option.isSome_iff_exists.mp ok,by simp [before,List.take_add_one,h]⟩

theorem path (hr : test.core.Runs runs) (x : Flow.Tape (test.core.env t) (runs t))
    (hi : i ≤ (runs t).length) :
    i ≤ (test.script t).length ∧ x.st i = before test t i := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,x.start⟩
  | succ i ih =>
    have lt : i < (runs t).length := hi
    have at_ := List.getElem?_eq_getElem lt
    have hv := x.step at_
    have ⟨bound,eq⟩ := ih lt.le
    have hl : i < (test.script t).length := by
      apply lt_of_le_of_ne bound
      intro e
      have pc : (x.st i).pc = (test.core.env t).code.length := by rw [eq,e,(steps test t).2.2]
      rw [Valid,pc,List.getElem?_eq_none (Nat.le_refl _)] at hv
      exact hv
    obtain ⟨l,line⟩ : ∃ l, (test.script t)[i]? = some l := ⟨_,List.getElem?_eq_getElem hl⟩
    have code := code_at test t line
    rw [← (at_line line).1,← eq] at code
    obtain ⟨_,_,h⟩ := valid_line code hv
    refine ⟨hl,?_⟩
    rw [(at_line line).2.2.2,← eq]
    exact (l.step h).resolve_right fun no => accepted hr at_ no.1

theorem prefix_pc (hr : test.core.Runs runs) (x : Flow.Tape (test.core.env t) (runs t))
    (hi : i < (runs t).length) :
    i < (test.script t).length ∧ (x.st i).pc = (test.core.env t).entry + i := by
  have lt : i < (test.script t).length := (path hr x hi).1
  rw [(path hr x hi.le).2]
  exact ⟨lt,(at_line (List.getElem?_eq_getElem lt)).1⟩

theorem bounded (hr : test.core.Runs runs) (t : Fin 4) :
    (runs t).length ≤ 10 := by
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  exact (path hr x le_rfl).1.trans (steps test t).1

theorem remaining (hr : test.core.Runs runs) {s : TState Reg}
    (run : Run (test.core.env t) (test.core.env t).start (runs t) s) :
    Exited (test.core.env t) s ↔ (runs t).length = (test.script t).length := by
  obtain ⟨x,rfl⟩ := Flow.of_run run
  rw [(path hr x le_rfl).2]
  have le := (path hr x le_rfl).1
  constructor
  · intro exited
    apply le.antisymm
    by_contra! h
    have line := List.getElem?_eq_getElem h
    rw [Exited,(at_line line).1,code_at test t line] at exited
    cases exited
  · intro h; rw [h,Exited,(steps test t).2.2]; simp

end Lachesis.PairRoom.Sample
