import Kernels.FA4SplitContext.FEdge

/-! # The ticket destination has a value even if the address was bad

An unset source could cause a failed step to forget the destination.
Here the only register source is defined, so that case is impossible.
-/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L} {v : Nat}

def addTicket : Instr Reg := .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4
  (.alu (.add 32)) 472 (.disp 35 64 0) [.imm 1]

theorem atomDefined (src : s.regs 35 = some v)
    (line : e.code[s.pc]? = some (none,addTicket))
    (step : Next e s r z) : ∃ y, z.regs 472 = some y := by
  rcases step with h|h
  · obtain ⟨_,_,did⟩ := took line rfl h
    simp only [addTicket,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at did
    cases_type* Exists And
    subst_vars
    simp [TState.adv,TState.set]
  cases h with
  | error _ code _ =>
    cases Option.some.inj (code.symm.trans line)
    simp [TState.past,addTicket,Instr.dsts]
  | @unset _ _ _ b full _ code stuck fill valid _ =>
    cases Option.some.inj (code.symm.trans line)
    obtain ⟨u,p,did⟩ := took (s:={s with regs:=full}) line rfl valid
    have same : full 35 = some v := fill 35 v src
    obtain ⟨out,after,yes⟩ : Can e s addTicket := by
      refine ⟨u,p,?_⟩
      simp only [addTicket,Instr.step,TState.val,src,same,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at did ⊢
      obtain ⟨_,a,_,b,_,c,_,d,_⟩ := did
      exact ⟨_,_,_,a,_,b,_,c,_,d,rfl⟩
    obtain ⟨x,y,answer⟩ := Can.valid line rfl (show Can e s addTicket from ⟨out,after,yes⟩)
    exact (stuck x y answer).elim

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.atomDefined
