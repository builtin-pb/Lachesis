import Batteries.Tactic.OpenPrivate
import Proofs.Kit.StepFacts

/-!
# A step reads the registers through its operands

Whether a line has a step on what it is told and picks depends on the registers only through its operands (`Guard.srcs`, `Instr.srcs`): two
states that differ in their registers alone and agree on them both have the step or neither (`step_congr`).
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s t : TState R}

open private bodySrcs from Tools.Operands

private theorem mapM_congr' {α β : Type} {f g : α → Option β} {xs : List α} (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, h x (.head _), ih fun a ha => h a (.tail _ ha)]

private theorem val_set_congr {d : R} {x : Nat} {a : Src R} (h : a.reg? ≠ some d → t.val env a = s.val env a) :
    (t.set d x).val env a = (s.set d x).val env a := by
  cases a <;> simp_all [Src.reg?, TState.val, TState.set] <;> split <;> simp_all

private theorem runBody_congr {last : List (Src R)} {body : LoopBody R} : ∀ {s t : TState R}, (∀ a ∈ bodySrcs last body, t.val env a = s.val env a) →
    Option.Rel (fun t s => ∀ a ∈ last, t.val env a = s.val env a) (runBody (TState.val env) t body) (runBody (TState.val env) s body) := by
  induction body with
  | nil => exact fun h => .some h
  | cons l b ih =>
    intro s t h
    obtain ⟨o, d, xs⟩ := l
    simp only [bodySrcs, List.mem_append, List.mem_filter, bne_iff_ne] at h
    simp only [runBody, mapM_congr' fun a ha => h a (.inl ha)]
    cases xs.mapM (s.val env) with
    | none => exact .none
    | some ys =>
      by_cases k : xs.length = o.arity ∧ (o.unspec ys).isNone = true
      · simp only [guard, k, Option.pure_def, Option.bind_eq_bind, Option.bind_some, and_self, ite_true]
        exact ih fun a ha => val_set_congr fun e => h a (.inr ⟨ha, e⟩)
      · simp only [guard, k, Option.bind_eq_bind, Option.bind_some, ite_false]; exact .none

private theorem closeBody_congr {body : LoopBody R} : ∀ {ws : List R}, (∀ a ∈ bodySrcs [] body, (∀ r, a.reg? = some r → r ∉ ws) → t.val env a = s.val env a) →
    closeBody env t ws body = closeBody env s ws body := by
  induction body with
  | nil => exact fun _ => rfl
  | cons l b ih =>
    intro ws h
    obtain ⟨o, d, xs⟩ := l
    simp only [bodySrcs, List.mem_append, List.mem_filter, bne_iff_ne] at h
    simp only [closeBody]
    rw [ih (ws := ws ++ [d]) fun a ha hw => h a (.inr ⟨ha, fun e => hw d e (by simp)⟩) fun r e hr => hw r e (by simp [hr])]
    congr 1
    refine mapM_congr' fun a ha => ?_
    split
    · next h' => rw [h _ (.inl ha) fun r e hr => by simp [e] at h'; exact h' hr]
    all_goals rfl

private theorem iter_congr {last : List (Src R)} {body : LoopBody R} {d : R} {x : Nat}
    (h : ∀ a ∈ (bodySrcs last body).filter (fun a => a.reg? != some d), t.val env a = s.val env a) :
    Option.Rel (fun t s => ∀ a ∈ last, t.val env a = s.val env a) (iter env t d body x) (iter env s d body x) :=
  runBody_congr fun a ha => val_set_congr fun e => h a (List.mem_filter.2 ⟨ha, bne_iff_ne.2 e⟩)

private theorem loop_congr {body : LoopBody R} {d p : R} {pos : Bool}
    (h : ∀ a ∈ (bodySrcs [] body).filter (fun a => a.reg? != some d), t.val env a = s.val env a) :
    Cond.loop env t d body p pos = Cond.loop env s d body p pos := by
  rw [Cond.loop, closeBody_congr fun a ha hw => h a (List.mem_filter.2 ⟨ha, bne_iff_ne.2 fun e => hw d e (.head _)⟩), Cond.loop]

private theorem copies_congr {sz : Span R}
    (h : ∀ a ∈ (match sz with | .bytes k => [k] | .tile bs => bs.flatten | .im2col cs os => cs ++ os), t.val env a = s.val env a)
    (dw sw : Win) (dst src : Nat) (m : Option Tmap) : env.copies t dw sw dst src m sz = env.copies s dw sw dst src m sz := by
  have hf {γ : Type} (f : Nat → γ) (xs : List (Src R)) (h : ∀ a ∈ xs, t.val env a = s.val env a) :
      xs.mapM (fun c => (t.val env c).map f) = xs.mapM fun c => (s.val env c).map f := mapM_congr' fun a ha => by rw [h a ha]
  cases sz with
  | bytes k => simp only [Env.copies, h k (.head _)]
  | tile bs => simp only [Env.copies, mapM_congr' fun b hb => hf (toInt 32) b fun a ha => h a (List.mem_flatten.2 ⟨b, hb, ha⟩)]
  | im2col cs os =>
    simp only [Env.copies, hf _ cs fun a ha => h a (List.mem_append_left _ ha), hf _ os fun a ha => h a (List.mem_append_right _ ha)]

private theorem isSome_bind_congr {A B : Type} {o : Option A} {f g : A → Option B} (h : ∀ a, (f a).isSome = (g a).isSome) :
    (o.bind f).isSome = (o.bind g).isSome := by cases o <;> [rfl; exact h _]

private theorem isSome_bind_congr' {A B : Type} {o o' : Option A} {f g : A → Option B} (h : o.isSome = o'.isSome) (k : ∀ a b, (f a).isSome = (g b).isSome) :
    (o.bind f).isSome = (o'.bind g).isSome := by cases o <;> cases o' <;> first | rfl | exact k _ _ | cases h

private theorem meet_congr {regs : R → Option Nat} {i : Instr R} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest rest' : List (List (Ev L))} {s1 s2 : Option (TState R)}
    (h : ∀ a ∈ i.srcs, TState.val env { s with regs } a = s.val env a) :
    (meetStep env { s with regs } i x ord told pick rest s1 ok).isSome = (meetStep env s i x ord told pick rest' s2 ok).isSome := by
  have hm : ∀ m ∈ i.mask, TState.val env { s with regs } m = s.val env m := by
    cases i <;> simp_all [Instr.mask, Instr.srcs, TState.val]
  unfold meetStep
  cases k : i.mask with
  | none => rfl
  | some m => simp only [Option.bind_eq_bind, Option.bind_some, hm m k, Option.isSome_bind]; rfl

set_option maxHeartbeats 1000000 in
/-- An instruction has its step on what it is told and picks from both of two states that agree on its operands, or from neither. -/
theorem Instr.step_congr {regs : R → Option Nat} {told : Told} {pick : Pick} {i : Instr R}
    (h : ∀ a ∈ i.srcs, TState.val env { s with regs } a = s.val env a) :
    (Instr.step env { s with regs } told pick i).isSome = (Instr.step env s told pick i).isSome := by
  have hm : ∀ xs : List (Src R), (∀ a ∈ xs, TState.val env { s with regs } a = s.val env a) →
      xs.mapM (TState.val env { s with regs }) = xs.mapM (s.val env) := fun _ => mapM_congr'
  have ho : ∀ o : Option (Src R), (∀ a, o = some a → TState.val env { s with regs } a = s.val env a) →
      o.mapM (TState.val env { s with regs }) = o.mapM (s.val env) := by rintro (_ | a) h; exacts [rfl, by simp [Option.mapM, h]]
  cases i
  case waitLoop o sc d a ph q body p pos hint =>
    simp only [Instr.srcs, List.mem_cons, List.mem_append, Option.mem_toList, or_imp, forall_and, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hr := fun x => iter_congr (last := [.reg p]) (x := x) h4
    simp only [Instr.step, h1, h2, ho _ h3]
    generalize hr 0 = h0, hr 1 = h1
    revert h0 h1
    cases iter env { s with regs } d body 0 <;> cases iter env s d body 0 <;> cases iter env { s with regs } d body 1 <;>
      cases iter env s d body 1 <;> rintro ⟨⟩ ⟨⟩ <;> simp_all [Exits, Guard.eval, Option.isSome_bind]
  case spin sem sp k d a body p pos =>
    simp only [Instr.srcs, List.mem_cons, or_imp, forall_and, forall_eq] at h
    simp only [Instr.step, h.1, loop_congr h.2]
    repeat refine isSome_bind_congr fun _ => ?_
    rfl
  case casSpin sem sp k d a srcs body p pos =>
    simp only [Instr.srcs, List.cons_append, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq] at h
    simp only [Instr.step, h.1, hm _ h.2.1, loop_congr h.2.2]
    repeat refine isSome_bind_congr fun _ => ?_
    rfl
  case mma k d o a aT b i ms sc en =>
    have : env.mmaOf { s with regs } k d o a aT b i ms sc en = env.mmaOf s k d o a aT b i ms sc en := by
      have hs := hm ms fun x hx => h x (by simp [Instr.srcs, hx])
      rcases sc with _ | ⟨⟨_, _⟩, _, _⟩ <;>
      simp only [Instr.srcs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.cons_append, or_imp, forall_and, forall_eq] at h <;>
      simp only [Env.mmaOf, h, hs]
    simp only [Instr.step, this]
    repeat refine isSome_bind_congr fun _ => ?_
    rfl
  case cpBulk dw sw dst src sz mb cm g =>
    have hb := ho mb fun a ha => h a (by cases sz <;> simp [Instr.srcs, ha])
    have hc := ho cm fun a ha => h a (by cases sz <;> simp [Instr.srcs, ha])
    have hs := copies_congr (sz := sz) fun a ha => h a (by cases sz <;> simp_all [Instr.srcs] <;> tauto)
    have hz := hm (match sz with | .bytes k => [k] | .tile bs => bs.flatten | .im2col cs os => cs ++ os)
      fun a ha => h a (by cases sz <;> simp_all [Instr.srcs] <;> tauto)
    cases sz <;> simp only [Instr.srcs, List.cons_append, List.mem_cons, or_imp, forall_and, forall_eq] at h <;>
      simp (zeta := false) only [Instr.step, h, hb, hc, hs, hz] <;> repeat refine isSome_bind_congr fun _ => ?_
    all_goals rfl
  case clcQuery fld =>
    simp only [Instr.srcs, List.mem_singleton, forall_eq] at h
    simp only [Instr.step, h]
    refine isSome_bind_congr fun _ => ?_
    cases fld <;> [rfl; exact isSome_bind_congr fun _ => rfl]
  case multimem op =>
    cases op <;> simp only [Instr.srcs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at h <;>
      simp only [Instr.step, h] <;> repeat refine isSome_bind_congr fun _ => ?_
    all_goals rfl
  case redAsync mb =>
    simp only [Instr.srcs, List.mem_cons, Option.mem_toList, or_imp, forall_and, forall_eq] at h
    cases mb <;> simp only [Instr.step, h, Option.mapM] <;> repeat refine isSome_bind_congr fun _ => ?_
    all_goals rfl
  case bar b n f =>
    have h' := h
    cases f <;> simp only [Instr.srcs, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at h <;>
      simp only [Instr.step, TState.barId, h, Option.bind_eq_bind, Option.bind_some] <;>
      repeat refine isSome_bind_congr fun _ => ?_
    all_goals exact meet_congr h'
  case mmaSync m k a b acc sat ds as_ bs cs =>
    simp only [Instr.step, hm cs fun a ha => h a (by simp [Instr.srcs, ha]), hm (as_ ++ bs) fun a ha => h a (by simp only [Instr.srcs, List.mem_append] at ha ⊢; exact .inl ha)]
    repeat first | exact meet_congr h | refine isSome_bind_congr fun _ => ?_
  all_goals
    have h' := h
    simp only [Instr.srcs, List.mem_cons, List.mem_append, List.mem_singleton, Option.mem_toList,
      List.not_mem_nil, or_false, List.cons_append, List.nil_append, forall_eq_or_imp, forall_eq, or_imp, forall_and] at h
    simp (zeta := false) (disch := first | exact h | exact h.2 | exact h.2.2 | fail) only [Instr.step, loadStep, tcStep, tcIssue, hm, ho, h]
    repeat' first | exact meet_congr h' | refine isSome_bind_congr fun _ => ?_ | refine isSome_bind_congr' (meet_congr h') fun _ _ => ?_ | simp only [h] | split
    all_goals try rfl

/-- **A line's step reads the registers only through its operands**: states that agree on them both have it, or neither. -/
theorem step_congr {regs : R → Option Nat} {told : Told} {pick : Pick} {g : Guard R} {i : Instr R}
    (h : ∀ a ∈ Guard.srcs g ++ i.srcs, TState.val env { s with regs } a = s.val env a) :
    (step env { s with regs } told pick g i).isSome = (step env s told pick g i).isSome := by
  have hg : g.eval env { s with regs } = g.eval env s := by
    rcases g with _ | ⟨p, _⟩ <;> [rfl; simp only [Guard.eval, h (.reg p) (by simp [Guard.srcs])]]
  simp only [step, hg]
  refine isSome_bind_congr fun b => ?_
  cases b <;> [rfl; exact Instr.step_congr fun a ha => h a (List.mem_append_right _ ha)]

end Lachesis
