import Tools.Operands

/-!
# Never-written operands on the thread step

Reading a never-written register faults (D82, December 8): a step reading one has none (`TState.val`, in `Valid`), so
a program whose admitted execution reaches it is undefined (`Prog.Undefined`), for an ALU source, a store's value, a
guard's predicate and an address alike (`alu_faults`, `st_faults`, `guard_faults`, `ld_faults`); a failing guard reads
its predicate only (`guard_skips`); from written operands the arms are plain equations (`alu_written`,
`guard_written`). T1000, T1001 (two reads of a never-written register differ) are covered by the fault. The
programs and claims are a check's, each record the event type's (`Rec`). Where a fault counts (on a path an admitted execution
takes): `Defects.lean`.
-/

namespace Lachesis.Operands

open Lachesis

/-! ## Never-written operands, over `Valid` -/

section Operands

/-- One instruction at pc 0, registers `Fin 2` (`0` never written), every global address `0` the word `0`. -/
def env1 (i : Instr (Fin 2)) (g : Guard (Fin 2) := none) : Env (Fin 2) Nat :=
  { code := [(g, i)], tid := 0, locate := fun sp _ n => if sp = .sp .global ∧ n = 0 then some 0 else none,
    wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains, round := fun _ => 0, bar := fun _ => 0, meet := fun _ _ => 0 }

/-- `%r0` written with 5. -/
def s5 : TState (Fin 2) := ({} : TState (Fin 2)).set 0 5

/-- An ALU step reading a never-written source faults: no step. -/
theorem alu_faults (r : StepOut Nat) (s' : TState (Fin 2)) :
    ¬Valid (env1 (.alu (.add 32) 1 [.reg 0, .imm 1])) {} r s' := by
  simp [Valid, step, Guard.eval, Instr.step, env1, TState.val]

/-- From a written source, the ALU's equation: `%r1 = 5 + 1`. -/
theorem alu_written : Valid (env1 (.alu (.add 32) 1 [.reg 0, .imm 1])) s5 ⟨[], []⟩ ((s5.set 1 6).adv) := by
  refine ⟨.all, .all 6, ?_⟩
  simp [step, Guard.eval, Instr.step, env1, s5, TState.val, TState.set, AluOp.apply,
    AluOp.arity, AluOp.gives, AluOp.unspec, AluOp.lanes, s5]

/-- A store of a never-written register faults: no step. -/
theorem st_faults (r : StepOut Nat) (s' : TState (Fin 2)) :
    ¬Valid (env1 (.st .weak (.sp .global) 4 (.imm 0) [.reg 0])) {} r s' := by
  simp [Valid, step, Guard.eval, Instr.step, env1, TState.val]

/-- A line guarded by a never-written predicate faults: no step. -/
theorem guard_faults (r : StepOut Nat) (s' : TState (Fin 2)) : ¬Valid (env1 (.bra 5) (some (0, true))) {} r s' := by
  simp [Valid, step, Guard.eval, env1, TState.val]

/-- A failing guard reads its predicate only: `@!%r0` on 5 skips an ALU line whose source `%r1` was never written. -/
theorem guard_skips : Valid (env1 (.alu (.add 32) 0 [.reg 1, .imm 1]) (some (0, false))) s5 ⟨[], []⟩ s5.adv :=
  ⟨.all, .all, by simp [step, Guard.eval, env1, s5, TState.val, TState.set]⟩

/-- Guarded by a written predicate, a branch goes the one way it gives: taken on 5 (nonzero), never skipped. -/
theorem guard_written (r : StepOut Nat) (s' : TState (Fin 2)) :
    Valid (env1 (.bra 5) (some (0, true))) s5 r s' ↔ r = ⟨[], []⟩ ∧ s' = { s5 with pc := 5 } := by
  constructor
  · rintro ⟨told, pick, h⟩
    simpa [step, Guard.eval, Instr.step, env1, s5, TState.val, TState.set, eq_comm] using h
  · rintro ⟨rfl, rfl⟩
    exact ⟨.all, .all, by simp [step, Guard.eval, Instr.step, env1, s5, TState.val, TState.set]⟩

/-- A load through a never-written address faults: no step. -/
theorem ld_faults (r : StepOut Nat) (s' : TState (Fin 2)) :
    ¬Valid (env1 (.ld .weak (.sp .global) 4 [1] (.reg 0))) {} r s' := by
  simp [Valid, step, Guard.eval, Instr.step, loadStep, env1, TState.val]

end Operands

#print axioms alu_faults
#print axioms alu_written
#print axioms st_faults
#print axioms guard_faults
#print axioms guard_skips
#print axioms guard_written
#print axioms ld_faults

end Lachesis.Operands
