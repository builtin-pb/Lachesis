import Proofs.Kit.Copy
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Warp.Uniform

/-! # An instruction with its operands replaced

A step reads its operands' values and nothing else of them. So an instruction whose operands are replaced by others of the
same values has the same steps. Two uses: operands as terms of a symbolic run, and those terms' numbers. -/
namespace Lachesis.Static
open Flow

variable {R S T : Type}

/-- Instruction `i` with destinations renamed by `d` and operands replaced by `f`; none for an instruction this module does
not know. -/
def carry (d : R → S) (f : Src R → Option (Src S)) : Instr R → Option (Instr S)
  | .ld o w k ds a => do return .ld o w k (ds.map d) (← f a)
  | .st o w k a xs => do return .st o w k (← f a) (← xs.mapM f)
  | .prefetchMap a => do return .prefetchMap (← f a)
  | .shfl .idx x p a b c m => do return .shfl .idx (d x) (d p) (← f a) (← f b) (← f c) (← f m)
  | .elect x p m => do return .elect (d x) (d p) (← f m)
  | .fence o => some (.fence o)
  | .mbInit a n => do return .mbInit (← f a) (← f n)
  | .arrive o w x a n t => do return .arrive o w (d x) (← f a) (← f n) (← f t)
  | .waitLoop o c x a .parity q [] p b h => do
    return .waitLoop o c (d x) (← f a) .parity (← f q) [] (d p) b (← h.mapM f)
  | .bar b n .sync => do return .bar (← f b) (← f n) .sync
  | .cluArrive o => some (.cluArrive o)
  | .cluWait => some .cluWait
  | .groupCommit b => some (.groupCommit b)
  | .asyncWait a => some (.asyncWait a)
  | .cpBulk dw sw a b (.tile [cs]) m k g => do
    return .cpBulk dw sw (← f a) (← f b) (.tile [← cs.mapM f]) (← m.mapM f) (← k.mapM f) g
  | .commit a k => do return .commit (← f a) (← k.mapM f)
  | .mma k a o b t c i ms sc en => do
    return .mma k (← f a) o (← f b) t (← f c) (← f i) (← ms.mapM f)
      (← sc.mapM fun s => do return ((← f s.1.1,s.1.2),(← f s.2.1,s.2.2))) (← f en)
  | .tcCp h a o b => do return .tcCp h (← f a) o (← f b)
  | .alloc a n => do return .alloc (← f a) (← f n)
  | .dealloc a n => do return .dealloc (← f a) (← f n)
  | .relinquish => some .relinquish
  | .tcLd h p ds a o k => do return .tcLd h p (ds.map d) (← f a) o k
  | .tcWait b => some (.tcWait b)
  | .createPolicy x a => do return .createPolicy (d x) (← f a)
  | .policy a => do return .policy (← f a)
  | .mapa x a b => do return .mapa (d x) (← f a) (← f b)
  | .exit => some .exit
  | _ => none

private theorem mapM_comp {A B C : Type} {f : A → Option B} {g : B → Option C} (xs : List A) :
    (xs.mapM f).bind (·.mapM g) = xs.mapM fun a => (f a).bind g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.pure_def,← ih]
    cases f a <;> [rfl;cases xs.mapM f <;> simp [Option.bind_eq_bind]]

private theorem vals {L : Type} {e : Env Nat L} {s : State} {f : Src Nat → Option (Src Nat)}
    (same : ∀ a b, f a = some b → s.val e a = s.val e b) {xs ys : List (Src Nat)} (h : xs.mapM f = some ys) :
    xs.mapM (s.val e) = ys.mapM (s.val e) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,hb,zs,hz,rfl⟩ := h
    simp only [List.mapM_cons,same _ _ hb,ih hz]

private theorem words {L : Type} {e : Env Nat L} {s : State} {f : Src Nat → Option (Src Nat)}
    (same : ∀ a b, f a = some b → s.val e a = s.val e b) {xs ys : List (Src Nat)} (h : xs.mapM f = some ys) :
    xs.mapM (fun c => (s.val e c).map (toInt 32)) = ys.mapM fun c => (s.val e c).map (toInt 32) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,hb,zs,hz,rfl⟩ := h
    simp only [List.mapM_cons,same _ _ hb,ih hz]

private theorem size {f : Src Nat → Option (Src Nat)} {xs ys : List (Src Nat)} (h : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,hb,zs,hz,rfl⟩ := h
    simp [ih hz]

private theorem opt {L : Type} {e : Env Nat L} {s : State} {f : Src Nat → Option (Src Nat)}
    (same : ∀ a b, f a = some b → s.val e a = s.val e b) {x y : Option (Src Nat)} (h : x.mapM f = some y) :
    x.mapM (s.val e) = y.mapM (s.val e) ∧ x.isSome = y.isSome := by
  cases x with
  | none => cases h; exact ⟨rfl,rfl⟩
  | some a =>
    simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at h
    obtain ⟨b,hb,rfl⟩ := h
    exact ⟨by simp [same _ _ hb],rfl⟩

open Lean Elab Tactic Meta in
/-- Add what `rule` says of every hypothesis it accepts. -/
local elab "each_gives " rule:term : tactic => do
  for d in (← withMainContext getLCtx) do
    if d.isImplementationDetail then continue
    try
      let g ← getMainGoal
      let g' ← g.withContext do
        let .lam _ ty b _ ← instantiateMVars (← elabTerm rule none true) | throwError "a rule is a function"
        unless ← isDefEq ty d.type do throwError "another hypothesis"
        let p ← instantiateMVars (b.instantiate1 d.toExpr)
        let (_,g') ← (← g.assert `fact (← instantiateMVars (← inferType p)) p).intro1
        return g'
      replaceMainGoal [g']
    catch _ => continue

open Lean Elab Tactic Meta in
/-- Rewrite the goal with `rule` at every hypothesis it accepts. -/
local elab "each_operand " rule:term : tactic => do
  for d in (← withMainContext getLCtx) do
    if d.isImplementationDetail then continue
    try
      let g ← getMainGoal
      let g' ← g.withContext do
        let .lam _ ty b _ ← instantiateMVars (← elabTerm rule none true) | throwError "a rule is a function"
        unless ← isDefEq ty d.type do throwError "another hypothesis"
        let eq ← instantiateMVars (b.instantiate1 d.toExpr)
        let res ← g.rewrite (← instantiateMVars (← g.getType)) eq
        g.replaceTargetEq res.eNew res.eqProof
      replaceMainGoal [g']
    catch _ => continue

set_option maxHeartbeats 4000000 in
/-- Operands of the same values, the same steps. -/
theorem carry_took {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {r : StepOut L} {f : Src Nat → Option (Src Nat)} {i j : Instr Nat}
    (same : ∀ a b, f a = some b → s.val e a = s.val e b) (h : carry id f i = some j) :
    Took e s i r z ↔ Took e s j r z := by
  revert h
  fun_cases carry id f i <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); subst_vars
  case case17 sc en _ _ _ _ _ _ _ _ _ _ q hs _ _ =>
    cases sc with
    | none =>
      cases hs
      simp only [Took,Instr.step,Env.mmaOf,Option.bind_eq_bind]
      each_operand fun h => same _ _ h
      each_operand fun h => vals same h
      rfl
    | some a =>
      simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,Option.bind_eq_some_iff,Option.some.injEq] at hs
      obtain ⟨b,⟨x,hx,y,hy,rfl⟩,rfl⟩ := hs
      simp only [Took,Instr.step,Env.mmaOf,Option.bind_eq_bind]
      each_operand fun h => same _ _ h
      each_operand fun h => vals same h
      rfl
  case case15 =>
    simp only [Took]
    refine exists_congr fun c => exists_congr fun p => ?_
    simp only [Instr.step,Env.copies_tile,List.flatten_singleton]
    each_operand fun h => same _ _ h
    each_operand fun h => vals same h
    each_operand fun h => words same h
    each_operand fun h => (opt same h).1
    rfl
  all_goals simp only [Took,Instr.step,loadStep,List.map_id,id_eq,tcStep,meetStep,Instr.mask,tcIssue,iter,runBody,
    Option.bind_eq_bind,Option.bind_some,TState.barId]
  all_goals
    each_operand fun h => same _ _ h
    each_operand fun h => vals same h
    each_operand fun h => size h
    each_operand fun h => (opt same h).1
  all_goals rfl

private theorem list {A B C : Type} {f : A → Option B} {g : B → Option C} {xs : List A} {ys : List B} (h : xs.mapM f = some ys) :
    ys.mapM g = xs.mapM fun a => (f a).bind g := by rw [← mapM_comp,h]; rfl

private theorem option {A B C : Type} {f : A → Option B} {g : B → Option C} {x : Option A} {y : Option B} (h : x.mapM f = some y) :
    y.mapM g = x.mapM fun a => (f a).bind g := by
  cases x with
  | none => cases h; rfl
  | some a =>
    simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at h
    obtain ⟨b,hb,rfl⟩ := h
    simp [hb]

private theorem scales {f : Src R → Option (Src S)} {g : Src S → Option (Src T)}
    {x : Option ((Src R × Nat) × (Src R × Nat))} {y : Option ((Src S × Nat) × (Src S × Nat))}
    (h : (x.mapM fun s => (f s.1.1).bind fun a => (f s.2.1).bind fun b => some ((a,s.1.2),b,s.2.2)) = some y) :
    (y.mapM fun s => (g s.1.1).bind fun a => (g s.2.1).bind fun b => some ((a,s.1.2),b,s.2.2)) =
      x.mapM fun s => ((f s.1.1).bind g).bind fun a => ((f s.2.1).bind g).bind fun b => some ((a,s.1.2),b,s.2.2) := by
  rw [option h]
  congr 1; funext s
  cases f s.1.1 <;> cases f s.2.1 <;> simp

/-- Replacing twice is replacing once. -/
theorem carry_comp {d : R → S} {f : Src R → Option (Src S)} {d' : S → T} {f' : Src S → Option (Src T)} {i : Instr R}
    {j : Instr S} (h : carry d f i = some j) :
    carry d' f' j = carry (d' ∘ d) (fun a => (f a).bind f') i := by
  have one {a : Src R} {b : Src S} (h : f a = some b) : f' b = (f a).bind f' := by rw [h]; rfl
  revert h
  fun_cases carry d f i <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); subst_vars
  all_goals simp only [carry,Option.bind_eq_bind,Option.pure_def,List.map_map]
  all_goals
    each_operand fun h => one h
    each_operand fun h => list h
    each_operand fun h => scales h
    each_operand fun h => option h
  all_goals rfl

private theorem all_list {f : Src R → Option (Src S)} {g : Src R → Option (Src T)} (more : ∀ a b, f a = some b → ∃ c, g a = some c)
    {xs : List (Src R)} {ys : List (Src S)} (h : xs.mapM f = some ys) : ∃ zs, xs.mapM g = some zs := by
  induction xs generalizing ys with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,hb,zs,hz,rfl⟩ := h
    obtain ⟨c,hc⟩ := more _ _ hb
    obtain ⟨ws,hw⟩ := ih hz
    exact ⟨c :: ws,by simp [hc,hw]⟩

private theorem all_option {A B C : Type} {f : A → Option B} {g : A → Option C} (more : ∀ a b, f a = some b → ∃ c, g a = some c)
    {x : Option A} {y : Option B} (h : x.mapM f = some y) : ∃ z, x.mapM g = some z := by
  cases x with
  | none => exact ⟨_,rfl⟩
  | some a =>
    simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at h
    obtain ⟨b,hb,rfl⟩ := h
    obtain ⟨c,hc⟩ := more _ _ hb
    exact ⟨some c,by simp [hc]⟩

/-- A replacement goes through where every operand's does. -/
theorem carry_total {d : R → S} {f : Src R → Option (Src S)} {d' : R → T} {g : Src R → Option (Src T)} {i : Instr R} {j : Instr S}
    (more : ∀ a b, f a = some b → ∃ c, g a = some c) (h : carry d f i = some j) : ∃ k, carry d' g i = some k := by
  revert h
  fun_cases carry d f i <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); subst_vars
  case case17 sc en _ _ _ _ _ _ _ _ _ _ q hs _ _ =>
    obtain ⟨_,hs⟩ := all_option (g := fun s => (g s.1.1).bind fun a => (g s.2.1).bind fun b => some ((a,s.1.2),b,s.2.2)) (by
      intro s _ h
      obtain ⟨_,h₁,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,h₂,_⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,h₁⟩ := more _ _ h₁
      obtain ⟨_,h₂⟩ := more _ _ h₂
      exact ⟨_,by rw [h₁,h₂]; rfl⟩) hs
    each_gives fun h => more _ _ h
    each_gives fun h => all_list more h
    cases_type* Exists
    exact ⟨_,by simp only [carry, *, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl⟩
  all_goals
    each_gives fun h => more _ _ h
    each_gives fun h => all_list more h
    each_gives fun h => all_option more h
    (try cases_type* Exists)
    exact ⟨_,by first | rfl | simp only [carry, *, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl⟩

/-- Destinations are renamed and nothing else. -/
theorem carry_writes {d : R → S} {f : Src R → Option (Src S)} {i : Instr R} {j : Instr S} (h : carry d f i = some j) :
    Instr.dsts j = (Instr.dsts i).map d := by
  revert h
  fun_cases carry d f i <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); subst_vars
  all_goals simp [Instr.dsts]

theorem carry_mask {d : R → S} {f : Src R → Option (Src S)} {i : Instr R} {j : Instr S} (h : carry d f i = some j) :
    j.mask.isSome = i.mask.isSome := by
  revert h
  fun_cases carry d f i <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); subst_vars
  all_goals rfl

#print axioms carry_took
#print axioms carry_comp
#print axioms carry_total
end Lachesis.Static
