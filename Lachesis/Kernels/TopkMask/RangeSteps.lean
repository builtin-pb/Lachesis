import Kernels.TopkMask.Code
import Kernels.TopkMask.RangeArgs

/-! # The nine parameter loads

The entry takes eight arguments. Each row takes the ninth, the
fallback scalar k. The plan either advances past a correct value or
stops at the record whose read must be justified. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches} {Q T : Type}

def paramRecord (t : S.Thread) (p : Var) (v : Val) : StepOut (Option Nat × Loc) :=
  ⟨[[.acc ⟨(List.range p.size).map (fun i => (some t.1.val, .byte p.name none i)),
    .read .weak .ret v⟩]], []⟩

def ParamEdge (P : Plan (Option Nat × Loc) Q T) (t : S.Thread)
    (m : Nat) (q q' : Q) (j : Nat) : Prop :=
  ∀ p, text.program.params[j]? = some p →
    let a := S.launches[t.1].ℓ.arg j
    (∃ tg, P.does m q (paramRecord t p (.num a)) tg m q') ∧
    ∀ v, v ≠ .num a → ∃ tg, P.stops m q (paramRecord t p v) tg

namespace History
variable (H : History S) {P : Plan (Option Nat × Loc) Q T} {t : S.Thread} {n pc m : Nat}
  {q q' : Q} {b : Regs}
include H

theorem param_step {j x : Nat} (live : Nat.blt pc Site.length = true)
    (line : (text.program.params[j]?).any fun p => decide
      (text.line pc = (none, .ld .weak (.sp .param) p.size [x] (.imm p.base))))
    (edge : ParamEdge P t m q q' j)
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n (pc + 1) m
      ((x, S.launches[t.1].ℓ.arg j) :: b) q') :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 1) pc m b q := by
  obtain ⟨p, hp, hl⟩ := (Option.any_eq_true _ _).mp line
  have elem : (S.prog.env t).elems (.sp .param) p.size 1 p.base =
      some [(List.range p.size).map fun i => (some t.1.val, .byte p.name none i)] := by
    rw [Env.elems_one, param_bytes (H.program t.1) t.2 hp]
    rfl
  have take (s : State) (told : Told) (pick : Pick) :
      Instr.step (S.prog.env t) s told pick (.ld .weak (.sp .param) p.size [x] (.imm p.base)) =
        some (paramRecord t p (told.own 0), (s.set x ((told.own 0).loaded p.size (pick.num 0))).adv) := by
    simp only [Instr.step, loadStep, TState.val, Option.bind_eq_bind, Option.bind_some,
      List.length_singleton, elem]
    rfl
  refine Flow.Go.step (H.ofText t) live (of_decide_eq_true hl)
    (fun s _ => ⟨.all, .all, _, _, take s .all .all⟩) ?_
  rintro s r z hs ⟨told, pick, ht⟩ _
  rw [take] at ht
  cases ht
  obtain ⟨does, stops⟩ := edge p hp
  by_cases ok : told.own 0 = .num (S.launches[t.1].ℓ.arg j)
  · obtain ⟨tg, hg⟩ := does
    have ha := (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).2.1
    have hd : S.launches[t.1.val].d = text.program := H.program t.1
    rw [hd] at ha
    have hv := KLaunch.field_arg ha hp
    simp only [Nat.field, pow_zero, Nat.div_one] at hv
    have loaded : (told.own 0).loaded p.size (pick.num 0) = S.launches[t.1].ℓ.arg j := by
      rw [ok, Val.loaded, pow_mul]
      exact hv
    rw [loaded, ok, show (s.set x (S.launches[t.1].ℓ.arg j)).adv.meets = m from hs.mt]
    exact .inl ⟨tg, q', _, _, _, hg, (hs.set x _).next, cont⟩
  · exact .inr (stops _ ok)

end History

def paramRegs (l : KLaunch) : Regs :=
  [(10, l.arg 8), (9, l.arg 7), (8, l.arg 6), (7, l.arg 5),
   (6, l.arg 4), (5, l.arg 2), (4, l.arg 1), (3, l.arg 0)]

namespace History
variable (H : History S) {P : Plan (Option Nat × Loc) Q T} {t : S.Thread} {n m : Nat} {b : Regs}
include H

/-- K34–41. -/
theorem params (q : Nat → Q)
    (edges : ∀ i < 8, ParamEdge P t m (q i) (q (i + 1)) (if i < 3 then i else i + 1))
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 8 m
      (paramRegs S.launches[t.1].ℓ ++ b) (q 8)) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 8) 0 m b (q 0) := by
  refine H.param_step (x := 3) rfl (by decide +kernel) (edges 0 (by decide)) ?_
  refine H.param_step (x := 4) rfl (by decide +kernel) (edges 1 (by decide)) ?_
  refine H.param_step (x := 5) rfl (by decide +kernel) (edges 2 (by decide)) ?_
  refine H.param_step (x := 6) rfl (by decide +kernel) (edges 3 (by decide)) ?_
  refine H.param_step (x := 7) rfl (by decide +kernel) (edges 4 (by decide)) ?_
  refine H.param_step (x := 8) rfl (by decide +kernel) (edges 5 (by decide)) ?_
  refine H.param_step (x := 9) rfl (by decide +kernel) (edges 6 (by decide)) ?_
  exact H.param_step (x := 10) rfl (by decide +kernel) (edges 7 (by decide)) cont

/-- K107. The following branch always selects k from the array. -/
theorem param72 {q q' : Q} (edge : ParamEdge P t m q q' 3)
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 73 m
      ((73, S.launches[t.1].ℓ.arg 3) :: b) q') :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 1) 72 m b q :=
  H.param_step (x := 73) rfl (by decide +kernel) edge cont

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.params
#print axioms Lachesis.TopkMask.History.param72
