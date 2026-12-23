import Proofs.Snapshot.Shared.Project.Interval
import Proofs.Snapshot.Shared.Project.Turns

/-! # Recovering individual definitions

Follow just the value of a specified register across intervening
branches and loops. An enabled instruction excludes the failed-step
alternative at that line even on an issued suffix.
-/

namespace Lachesis.Project
open Flow

theorem Issued.alu {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}
    {op : AluOp} {args : List (Src Nat)} {vs : List Nat} {on : Bool} {g : Guard Nat} {d : Nat}
    (step : Issued e s r z) (line : e.code[s.pc]? = some (g,.alu op d args))
    (clean : s.fault = false) (cond : Guard.eval e s g = some on)
    (operands : args.mapM (s.val e) = some vs)
    (arity : args.length = op.arity := by rfl)
    (det : op.unspec vs = none := by rfl) :
    z = (if on then s.set d (op.apply vs) else s).adv := by
  cases on
  · have skip := Flow.skip line cond clean
    have ok : Ready e s := ⟨_,_,skip.1⟩
    exact (skip.2 _ _ (ok.valid step)).2
  have can : Can e s (.alu op d args) := by
    refine ⟨op.apply vs,⟨[],[]⟩,(s.set d (op.apply vs)).adv,?_⟩
    simp [Instr.step,operands,arity,AluOp.gives,det,guard]
  have ready : Ready e s := can.valid line cond clean
  obtain ⟨n,h⟩ := took line cond clean (ready.valid step)
  simp only [Instr.step,Option.bind_eq_bind,operands,Option.bind_some,Option.bind_eq_some_iff,
    Option.guard_eq_some',AluOp.gives,det,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,⟨_,eq⟩,_,res⟩ := h
  simp at eq
  subst n
  exact res.symm

end Lachesis.Project

namespace Lachesis.Project.Trace

open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    (x : Trace e rs) {j p q d : Nat} {g : Guard Nat} {i : Instr Nat}

theorem unfaulted (start : x.st 0 = e.start) (le : j ≤ rs.length)
    (site : e.code[(x.st j).pc]? = some (g,i)) (plain : i.mask = none) :
    (x.st j).fault = false := by
  cases j with
  | zero => rw [start]; rfl
  | succ j =>
    rcases x.step (List.getElem?_eq_getElem (show j < rs.length from le)) with v | ⟨_,_,past⟩
    · cases hf : (x.st (j+1)).fault with
      | false => rfl
      | true =>
        obtain ⟨g',i',_,_,atPc,mask,_⟩ := Warp.step_fault v hf
        rw [Warp.fault_state v hf] at site
        cases atPc.symm.trans site
        rw [plain] at mask
        contradiction
    · rw [past.1]; rfl

theorem calculate {o : AluOp} {args : List (Src Nat)} {xs : List Nat} (start : x.st 0 = e.start)
    (entry : e.entry = 0) (le : j ≤ rs.length)
    (cert : Interval.check ⟨p+1,q,[d]⟩ e.code)
    (site : e.code[p]? = some (none,.alu o d args))
    (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q)
    (read : ∀ k, k < j → (x.st k).pc = p → args.mapM ((x.st k).val e) = some xs)
    (ar : args.length = o.arity := by rfl)
    (det : o.unspec xs = none := by rfl) :
    (x.st j).regs d = some (o.apply xs) := by
  obtain ⟨k,prior,whereAt,_,carry⟩ := Interval.source x cert (by rw [start]; exact entry) le lo hi
  have operands := read _ prior whereAt
  have line : e.code[(x.st k).pc]? = some (none,.alu o d args) := by rwa [whereAt]
  have hf := x.unfaulted start (by omega) line rfl
  have step := x.step (List.getElem?_eq_getElem (show k < rs.length by omega))
  have after := step.alu line hf (on:=true) rfl operands ar det
  rw [carry _ List.mem_cons_self,after]
  simp [TState.adv,TState.set]

end Lachesis.Project.Trace
