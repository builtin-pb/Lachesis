import Proofs.Snapshot.Shared.Project.Interval

/-!
# The first meeting, including a failed meeting

Up to the first meeting of a straight-line prefix the instruction
number equals the record number and the meeting counter is zero.
This is true even when some earlier line was stuck and passed by
`Prog.Past`. No assumption about successful loads is needed.
-/

namespace Lachesis.Project
open Flow Warp

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {s z : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat} {j p : Nat}

def plain (code : List Line) (p : Nat) : Bool :=
  (code.take p).all fun l => !isBranch l.2 && l.2.mask.isNone

omit [DecidableEq L] in
theorem plain.line (checked : plain e.code p) {k : Nat} (lt : k < p)
    (site : e.code[k]? = some (g,i)) : isBranch i = false ∧ i.mask = none := by
  have h : (g,i) ∈ e.code.take p :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt lt]; exact site)
  simpa using List.all_eq_true.mp checked _ h

private theorem simple_step (site : e.code[s.pc]? = some (g,i))
    (line : isBranch i = false ∧ i.mask = none) (v : Valid e s r z) :
    z.fault = false ∧ z.meets = s.meets ∧ (z.pc = s.pc+1 ∨ z.pc = e.code.length) := by
  obtain ⟨_,_,_,atLine,f⟩ := stepFacts v
  cases atLine.symm.trans site
  have hf : z.fault = false := by
    by_contra! bad
    obtain ⟨_,_,_,_,pc,mask,_⟩ := step_fault v (by simpa using bad)
    cases pc.symm.trans site
    rw [line.2] at mask
    contradiction
  exact ⟨hf,by simpa [line.2] using f.meets hf,nextPc_plain line.1 (f.pc hf)⟩

theorem Issued.simple (issued : Issued e s r z) (site : e.code[s.pc]? = some (g,i))
    (line : isBranch i = false ∧ i.mask = none) (live : z.pc ≠ e.code.length)
    (hf : s.fault = false) :
    z.fault = false ∧ z.meets = s.meets ∧ z.pc = s.pc+1 := by
  rcases issued with v | ⟨_,_,past⟩
  · obtain ⟨hf,hm,hp⟩ := simple_step site line v
    exact ⟨hf,hm,hp.resolve_right live⟩
  refine ⟨by rw [past.1]; rfl,by rw [past.1]; simp [TState.clearFault,hf],?_⟩
  rcases past.2.1 with h | ⟨a,r',b,same,v,h⟩
  · exact h
  have other : e.code[a.pc]? = some (g,i) := by rwa [same]
  have := (simple_step other line v).2.2
  omega

namespace Trace
variable (x : Trace e rs)

theorem head (start : x.st 0 = e.start) (entry : e.entry = 0) (checked : plain e.code p)
    (lt : j < rs.length) (le : j ≤ p) :
    (x.st j).pc = j ∧ (x.st j).meets = 0 ∧ (x.st j).fault = false := by
  induction j with
  | zero => rw [start]; exact ⟨entry,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨pc,hm,free⟩ := ih (by omega) (by omega)
    obtain ⟨_,_,hit,_⟩ := (x.step (List.getElem?_eq_getElem lt)).frame
    have live : (x.st (j+1)).pc ≠ e.code.length := by intro eq; simp [eq] at hit
    have current := x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt lt))
    obtain ⟨_,_,site,_⟩ := current.frame
    obtain ⟨hf,hm',next⟩ := current.simple site (plain.line (e := e) checked (by omega) site) live free
    exact ⟨by omega,hm'.trans hm,hf⟩

/-- No return to a closed initial interval. -/
theorem past_head (once : Interval.check ⟨0,p,[]⟩ e.code)
    {k : Nat} (high : p < (x.st k).pc) (after : k ≤ j) (le : j ≤ rs.length) :
    p < (x.st j).pc := by
  obtain ⟨small,cert⟩ := Bool.and_eq_true_iff.mp once
  have : p < e.code.length := of_decide_eq_true small
  induction j, after using Nat.le_induction with
  | base => exact high
  | succ j _ ih =>
    have prev := ih (by omega)
    obtain ⟨g,i,line,step,_⟩ := (x.step (List.getElem?_eq_getElem
      (show j < rs.length from le))).frame
    have ok := List.all_eq_true.mp cert ((g,i),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 line)
    simp [Interval.test,Interval.Inside,prev.not_ge,List.all_eq_true] at ok
    rcases step with stay | adv | ⟨done,_⟩ | edge
    · omega
    · omega
    · omega
    exact ok.2 _ edge

end Trace
end Lachesis.Project
