import Proofs.Kit.Step

/-!
# A loop's exit is its body's

A recognized loop's wait carries its body closed at the loop's start (`closeBody`), so that its condition names no
launch and no register (`Cond.loop`). `Cond.loop_iter` shows that this loses nothing: on every value read, the condition
answers just where the body run in the thread's own registers (`iter`) has a result, and says whether the branch back is
then not taken (`Exits`).
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s : TState R}

/-- The closed registers `c` hold what the thread's `t` hold in those of `ws`, and `t` keeps `s`'s others. -/
private def Agree (s : TState R) (ws : List R) (t : TState R) (c : TState Nat) : Prop :=
  (∀ r ∈ ws, c.regs (ws.idxOf r) = t.regs r) ∧ ∀ r, r ∉ ws → t.regs r = s.regs r

private theorem Agree.set {ws : List R} {t : TState R} {c : TState Nat} (h : Agree s ws t c) (d : R) (v : Nat) :
    Agree s (ws ++ [d]) (t.set d v) (c.set ((ws ++ [d]).idxOf d) v) := by
  have hd : d ∈ ws ++ [d] := by simp
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · by_cases e : r = d
    · subst e; simp [TState.set]
    · have hw : r ∈ ws := by simpa [e] using hr
      have ne : (ws ++ [d]).idxOf r ≠ (ws ++ [d]).idxOf d := fun h => e ((List.idxOf_inj hr).mp h)
      simp only [TState.set, ne, e, if_false]
      rw [List.idxOf_append_of_mem hw]
      exact h.1 r hw
  · have hr : r ∉ ws ∧ r ≠ d := by simpa using hr
    simp only [TState.set, hr.2, if_false]
    exact h.2 r hr.1

/-- Closing a body reads of the launch its operands' values alone. -/
theorem closeBody_congr {L' : Type} {env' : Env R L'} (h : TState.val env' = TState.val env) :
    ∀ (b : LoopBody R) (ws : List R), closeBody env' s ws b = closeBody env s ws b
  | [], _ => rfl
  | (o, d, xs) :: b, ws => by simp only [closeBody, h, closeBody_congr h b]

theorem Cond.loop_congr {L' : Type} {env' : Env R L'} (h : TState.val env' = TState.val env) {d p : R} {pos : Bool}
    {body : LoopBody R} : Cond.loop env' s d body p pos = Cond.loop env s d body p pos := by
  simp only [Cond.loop, closeBody_congr h]

/-- One operand, closed. -/
private theorem operand {ws : List R} {t : TState R} {c : TState Nat} (h : Agree s ws t c) {x : Src R} {y : Src Nat}
    (hy : (match x.reg?.filter ws.contains, x with
      | none, _ => .imm <$> s.val env x
      | some r, .reg _ => some (.reg (ws.idxOf r))
      | _, _ => none) = some y) : closedVal c y = t.val env x := by
  have out : ∀ {r}, ws.contains r = false → t.regs r = s.regs r := fun hr => h.2 _ (by simpa using hr)
  cases x with
  | reg r =>
    by_cases hr : ws.contains r
    · simp only [Src.reg?, Option.filter, hr, if_true, Option.some.injEq] at hy
      subst hy
      exact h.1 r (by simpa using hr)
    · have hr := Bool.eq_false_iff.mpr hr
      simp only [Src.reg?, Option.filter, hr, Bool.false_eq_true, if_false, TState.val, Option.map_eq_map,
        Option.map_eq_some_iff] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      simp [closedVal, TState.val, out hr, hn]
  | disp r w k =>
    by_cases hr : ws.contains r
    · simp only [Src.reg?, Option.filter, hr, if_true] at hy; cases hy
    · have hr := Bool.eq_false_iff.mpr hr
      have hn : r ∉ ws := by simpa using hr
      cases hs : s.regs r <;> simp [Src.reg?, Option.filter, hn, TState.val, hs] at hy
      subst hy
      simp [closedVal, TState.val, out hr, hs]
  | _ => simp only [Src.reg?, Option.filter, TState.val, Option.map_eq_map, Option.map_some, Option.some.injEq] at hy
         subst hy; simp [closedVal, TState.val]

private theorem operands {ws : List R} {t : TState R} {c : TState Nat} (h : Agree s ws t c) :
    ∀ {xs : List (Src R)} {ys : List (Src Nat)}, (xs.mapM fun x => match x.reg?.filter ws.contains, x with
      | none, _ => .imm <$> s.val env x
      | some r, .reg _ => some (.reg (ws.idxOf r))
      | _, _ => none) = some ys → ys.mapM (closedVal c) = xs.mapM (t.val env) ∧ ys.length = xs.length
  | [], ys, hy => by simp at hy; subst hy; simp
  | x :: xs, ys, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨y, hx, ys, hs, rfl⟩ := hy
    obtain ⟨e, l⟩ := operands h hs
    simp only [List.mapM_cons, operand h hx, e, List.length_cons, l, and_self]

/-- A body and its closed form run alike: both have a result or neither, and the results agree. -/
private theorem closed_run : ∀ {b : LoopBody R} {b' : LoopBody Nat} {ws : List R} {t : TState R} {c : TState Nat},
    Agree s ws t c → closeBody env s ws b = some b' →
    Option.Rel (Agree s (ws ++ b.map (·.2.1))) (runBody (TState.val env) t b) (runBody closedVal c b')
  | [], b', ws, t, c, h, hb => by
    simp only [closeBody, Option.some.injEq] at hb; subst hb
    simpa [runBody] using h
  | (o, d, xs) :: b, b', ws, t, c, h, hb => by
    simp only [closeBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
    obtain ⟨ys, hy, b₁, hb, rfl⟩ := hb
    obtain ⟨e, l⟩ := operands h hy
    simp only [runBody, e, l]
    cases hv : xs.mapM (t.val env) with
    | none => exact .none
    | some vs =>
      by_cases g : xs.length = o.arity ∧ o.unspec vs = none
      · simpa [guard, g.1, g.2] using closed_run (h.set d (o.apply vs)) hb
      · have g : ¬(xs.length = o.arity ∧ (o.unspec vs).isNone) := by simpa using g
        simp only [guard, Option.bind_eq_bind, Option.bind_some, if_neg g]; exact .none

private theorem started (d : R) (x : Nat) : Agree s [d] (s.set d x) (TState.set {} 0 x) :=
  ⟨fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [TState.set],
    fun r hr => by have : r ≠ d := by simpa using hr
                   simp [TState.set, this]⟩

/-- **A wait's condition is its loop's exit**: on value `x`, it has an answer just where an attempt that reads `x` does
(a register written in the loop holds the branch's predicate), and the answer is whether the branch back is not taken. -/
theorem Cond.loop_iter {d p : R} {pos : Bool} {body : LoopBody R} {c : Cond} (hc : Cond.loop env s d body p pos = some c)
    (hp : p ∈ d :: body.map (·.2.1)) (x : Nat) :
    c.eval (.num x) = ((iter env s d body x).bind (·.regs p)).map fun v => (v != 0) != pos := by
  obtain ⟨b, hb, rfl⟩ := by simpa [Cond.loop, Option.bind_eq_some_iff] using hc
  have hr := closed_run (started d x) hb
  simp only [Cond.eval, iter]
  generalize runBody (TState.val env) (s.set d x) body = u at hr ⊢
  generalize runBody closedVal (TState.set {} 0 x) b = v at hr ⊢
  cases hr with
  | none => rfl
  | some h => simp only [Option.bind_some, List.singleton_append] at h ⊢; rw [h.1 p hp]

/-- Where the condition answers, the attempt has a result. -/
theorem Cond.loop_leaves {d p : R} {pos a : Bool} {body : LoopBody R} {c : Cond} {x : Nat}
    (hc : Cond.loop env s d body p pos = some c) (h : c.eval (.num x) = some a) : ∃ s1, iter env s d body x = some s1 := by
  obtain ⟨b, hb, rfl⟩ := by simpa [Cond.loop, Option.bind_eq_some_iff] using hc
  have hr := closed_run (started d x) hb
  simp only [Cond.eval, iter] at h ⊢
  generalize runBody (TState.val env) (s.set d x) body = u at hr ⊢
  generalize runBody closedVal (TState.set {} 0 x) b = v at hr h
  cases hr with
  | none => cases h
  | some => exact ⟨_, rfl⟩

theorem Cond.loop_exits {d p : R} {pos : Bool} {body : LoopBody R} {c : Cond}
    (hc : Cond.loop env s d body p pos = some c) : ∃ b q, c = .exits b q pos := by
  obtain ⟨b, -, rfl⟩ := by simpa [Cond.loop, Option.bind_eq_some_iff] using hc
  exact ⟨_, _, rfl⟩

/-- A loop that compares the value read with `x`, which it does not write: its exit, -/
theorem Cond.loop_cmp {d p : R} (hp : p ≠ d) {x : Src R} (hx : x.reg? ≠ some d) {c : Cmp} {w : Nat} {sg pos : Bool} :
    Cond.loop env s d [(.setp c w sg, p, [.reg d, x])] p pos = (s.val env x).map fun n => .cmp c w sg n pos := by
  have hd : d ≠ p := Ne.symm hp
  cases x <;> simp_all [Cond.loop, closeBody, Src.reg?, Option.filter, Cond.cmp, TState.val, List.idxOf_cons, Ne.symm] <;>
    cases s.regs _ <;> simp_all [Ne.symm]

/-- and the registers after an attempt that reads `v`. -/
theorem iter_cmp {d p : R} {x : Src R} (hx : x.reg? ≠ some d) {c : Cmp} {w v : Nat} {sg : Bool} :
    iter env s d [(.setp c w sg, p, [.reg d, x])] v =
      (s.val env x).map fun n => (s.set d v).set p (AluOp.apply (.setp c w sg) [v, n]) := by
  have hv : (s.set d v).val env x = s.val env x := by
    cases x <;> simp_all [TState.val, TState.set, Src.reg?]
  have hd : (s.set d v).val env (.reg d) = some v := by simp [TState.val, TState.set]
  simp only [iter, runBody, List.mapM_cons, List.mapM_nil, hd, hv]
  cases s.val env x <;> simp [AluOp.arity, AluOp.unspec, AluOp.lanes]

omit [DecidableEq R] in
/-- One comparison's answer. -/
theorem Cond.eval_cmp (c : Cmp) (w : Nat) (sg : Bool) (n : Nat) (back : Bool) (x : Nat) :
    (Cond.cmp c w sg n back).eval (.num x) = some (c.on w sg x n != back) := by
  cases h : c.on w sg x n <;>
    simp [Cond.cmp, Cond.eval, runBody, closedVal, TState.set, AluOp.apply, AluOp.arity, AluOp.unspec, AluOp.lanes, h]

#print axioms Cond.loop_iter

end Lachesis
