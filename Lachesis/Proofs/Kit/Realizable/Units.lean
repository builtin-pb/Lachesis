import Proofs.Kit.Kit

/-!
# What a unit holds

Every copy names a read of its own unit. An MMA issues only operands and a possible result, so no signal in it needs to
precede a result. The only read-modify-writes are reductions and signals, whose locations come from the ordinary address
map, at each destination of a multicast too. Only a copy of boxes reads a map, the one at its operand's address where the
launch places none there.
-/

namespace Lachesis.Realizable

open Front Lachesis.Real

variable {R L : Type} [DecidableEq R] {env : Env R L} {s t : TState R} {r : StepOut L}

omit [DecidableEq R] in
private theorem located {w a k n ls} (h : env.bytes w a k n = some ls) :
    ∀ l ∈ ls, ∃ w n, env.locate w 1 n = some l := by
  obtain ⟨_, _, row⟩ := Option.bind_eq_some_iff.mp h
  intro l hl
  obtain ⟨_, _, he⟩ := mapM_mem row l hl
  exact ⟨_, _, he⟩

omit [DecidableEq R] in
/-- An MMA reads no map in memory: its operands are shared memory, Tensor Memory and the accumulator. -/
theorem mmaReads_no_map {x : Mma} {ss : List (Side L)} {h : Nat} {rs} (hr : env.mmaReads x ss h = some rs) (b) :
    ∀ p ∈ rs, p.2 ≠ .map b := by
  unfold Env.mmaReads at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
  obtain ⟨c, -, hr⟩ := hr
  split_ifs at hr <;> cases hsc : x.scales <;> simp only [hsc] at hr <;>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hr <;>
    cases_type* Exists And <;> subst_vars <;>
    simp only [List.forall_mem_cons, List.forall_mem_append]
  all_goals (repeat' apply And.intro)
  all_goals first
    | (simp; done)
    | (rintro ⟨a, o⟩ hq
       obtain ⟨_,_,hh⟩ := mapM_mem (by assumption) _ hq
       simp only [Option.map_eq_some_iff] at hh
       obtain ⟨_,_,hh⟩ := hh
       cases hh
       simp)

/-- Read off the values that a step's `do` block binds, as far as its result or the rendezvous it ends in. -/
local macro "binds " h:ident : tactic => `(tactic| (
  try simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at $h:ident
  repeat (rw [Option.bind_eq_some_iff] at $h:ident; obtain ⟨_, _, $h⟩ := $h)))

set_option maxHeartbeats 2500000 in
/-- What an instruction's step puts in a unit. -/
theorem step_unit {i : Instr R} {told : Told} {pick : Pick} (h : Instr.step env s told pick i = some (r, t)) {bs} (hb : bs ∈ r.unit) :
    (∀ fp src, (⟨fp, .copy src⟩ : Access L Nat .unit) ∈ bs →
      ∃ fp' o v, bs[src]? = some ⟨fp', .read .weak (.feed o) v⟩) ∧
    (∀ d shape ws, Ev.issue (.mma d shape ws) ∈ r.own[0]?.getD [] → ∀ a ∈ bs, tier a ≤ 2) ∧
    (∀ fp a u o v, ⟨fp, .rmw a u o v⟩ ∈ bs → ∀ l ∈ fp, ∃ w n, env.locate w 1 n = some l) ∧
    ∀ x ∈ bs, ∀ b, x.op.operand? = some (.map b) → ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g ∧
      (∀ k, sz ≠ .bytes k) ∧ s.val env (if sw = .sp .global then src else dst) = some b ∧ env.tmap b = none := by
  cases i
  case cpBulk dw sw dst src sz mb cm g =>
    obtain ⟨⟨rest, own, -⟩, -⟩ := cpBulk_own h
    refine ⟨fun fp j hx => ?_, by cases mb <;> simp [own], fun fp a u o v hx => ?_, fun x hx b hr => ?_⟩
    all_goals
      obtain ⟨_,_,e,at_,-,box,no⟩ | ⟨_,_,e,-⟩ | ⟨_,_,_,-,-,⟨_,_,_,_,-,e,hm⟩ | ⟨-,e | ⟨_,_,_,_,e,he⟩⟩⟩ := bulk_access h hb hx <;>
        first | cases e | (rw [e] at hr; cases hr)
    · exact ⟨_,_,_,he⟩
    · exact located hm
    · cases hr; exact ⟨_,_,_,_,_,_,_,_,rfl,box,at_,no⟩
    all_goals cases hr
  case mma =>
    binds h
    cases h
    obtain ⟨_,_,hh⟩ := mapM_mem (by assumption) bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    obtain ⟨rs, hr, _, _, ds, _, rfl⟩ := hh
    refine ⟨fun _ _ hx => ?_, fun _ _ _ _ x hx => ?_, fun _ _ _ _ _ hx => ?_, fun x hx b e => ?_⟩ <;> rcases List.mem_append.1 hx with hx | hx
    all_goals first
      | (obtain ⟨⟨⟨_, o⟩, _⟩, hp, e'⟩ := List.mem_map.1 hx
         first
           | (cases e'; done)
           | (cases e'; exact Nat.zero_le _)
           | (cases e'; cases e; exact (mmaReads_no_map hr b _ (List.fst_mem_of_mem_zipIdx hp) rfl).elim))
      | (split at hx <;> simp at hx <;> (try subst x) <;> first | exact le_rfl | cases e)
  case tryCancel | commit | tcCp =>
    binds h
    cases h
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    try casesm* _ × _
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    cases_type* And Exists
    subst_vars
    refine ⟨by simp [Access.signal], by simp, ?_, by simp [Access.signal, Op.operand?]⟩
    intro fp a u o v hw
    first
    | solve | simp at hw
    | solve
      | simp [Access.signal] at hw
        cases_type* And
        subst_vars
        exact located (by assumption)
  case cpReduce =>
    binds h
    cases h
    obtain rfl := List.mem_singleton.1 hb
    refine ⟨by simp, by simp, ?_, by simp [Op.operand?]⟩
    intro fp a u o v hw
    simp at hw
    cases_type* And Exists
    subst_vars
    intro l hl
    exact located (by assumption) l (List.mem_of_mem_drop (List.mem_of_mem_take hl))
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    split_ifs at * <;> (try simp [Option.bind_eq_some_iff] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp_all [Op.operand?]
  case stAsync =>
    binds h
    cases h
    obtain rfl := List.mem_singleton.1 hb
    refine ⟨by simp [Access.signal], by simp, ?_, ?_⟩
    · intro fp a u o v hw
      simp [Access.signal] at hw
      cases_type* And
      subst_vars
      exact located (by assumption)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simp [Op.operand?]
      · obtain rfl := List.mem_singleton.1 hx; simp [Access.signal, Op.operand?]
  case redAsync _ _ _ _ _ mb =>
    binds h
    cases h
    obtain rfl := List.mem_singleton.1 hb
    refine ⟨by simp [Access.signal], by simp, ?_, by simp [Access.signal, Op.operand?]⟩
    intro fp a u o v hw
    cases mb <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at * <;>
      cases_type* And Exists Or <;> subst_vars <;> first
        | exact located (by assumption)
        | simp at *
    subst_vars
    exact located (by assumption)
  case cpArrive =>
    binds h
    cases h
    obtain rfl := List.mem_singleton.1 hb
    refine ⟨by simp [Access.signal], by split <;> simp, ?_, by simp [Access.signal, Op.operand?]⟩
    intro fp a u o v hw
    simp [Access.signal] at hw
    cases_type* And
    subst_vars
    exact located (by assumption)
  case tcLd | tcSt =>
    binds h
    rw [(tcIssue_events (P := fun _ => True) h (by simp) trivial trivial).2] at hb
    obtain rfl := List.mem_singleton.1 hb
    simp [Op.operand?, tier]
  case cpFenceProxy => simp [cpFenceProxy_unit h] at hb
  all_goals
    binds h
    (try (split at h <;> binds h)) <;> first
      | (cases h; done)
      | (cases h; first | (cases hb; done) | (split at hb <;> cases hb))
      | simp [meetStep_unit h] at hb
      | simp [tcStep_unit h] at hb

/-- What a line's step puts in a unit (`step_unit`). -/
theorem unit_facts (h : Valid env s r t) {bs} (hb : bs ∈ r.unit) :
    (∀ fp src, (⟨fp, .copy src⟩ : Access L Nat .unit) ∈ bs →
      ∃ fp' o v, bs[src]? = some ⟨fp', .read .weak (.feed o) v⟩) ∧
    (∀ d shape ws, Ev.issue (.mma d shape ws) ∈ r.own[0]?.getD [] → ∀ a ∈ bs, tier a ≤ 2) ∧
    (∀ fp a u o v, ⟨fp, .rmw a u o v⟩ ∈ bs → ∀ l ∈ fp, ∃ w n, env.locate w 1 n = some l) ∧
    ∀ x ∈ bs, ∀ b, x.op.operand? = some (.map b) →
      ∃ c dw sw dst src sz mb cm g, env.code[s.pc]? = some (c, .cpBulk dw sw dst src sz mb cm g) ∧
        (∀ k, sz ≠ .bytes k) ∧ s.val env (if sw = .sp .global then src else dst) = some b ∧ env.tmap b = none := by
  unfold Valid at h
  split at h
  · rename_i c i line
    rcases post_of_step h with ⟨-,_,_,h⟩ | ⟨-,rfl,-⟩
    · obtain ⟨h1, h2, h3, h4⟩ := step_unit h hb
      refine ⟨h1, h2, h3, fun x hx b hr => ?_⟩
      obtain ⟨_,_,_,_,_,_,_,_,rfl,k⟩ := h4 x hx b hr
      exact ⟨_,_,_,_,_,_,_,_,_,line,k⟩
    · cases hb
  · exact h.elim

theorem sourced (h : Valid env s r t) : r.Sourced :=
  fun _ hb _ _ _ hj => (unit_facts h hb).1 _ _ (List.mem_of_getElem? hj)

/-- A unit reads a map in memory only at a tensor copy (`Instr.cpBulk` of a span other than `.bytes`) whose map operand
names no map the launch places (`Env.tmap`): no other line's step names a map operand. -/
theorem unit_no_map (h : Valid env s r t)
    (hc : ∀ g dw sw dst src sz mb cm gg, env.code[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm gg) →
      sz matches .bytes _ ∨ ∀ n, s.val env (if sw = .sp .global then src else dst) = some n → (env.tmap n).isSome)
    {bs} (hb : bs ∈ r.unit) : ∀ x ∈ bs, ∀ b, x.op.operand? ≠ some (.map b) := by
  intro x hx b hr
  obtain ⟨_,_,_,_,_,sz,_,_,_,line,box,at_,no⟩ := (unit_facts h hb).2.2.2 x hx b hr
  rcases hc _ _ _ _ _ _ _ _ _ line with hb | hp
  · cases sz <;> [exact box _ rfl; cases hb; cases hb]
  · simpa [no] using hp _ at_

#print axioms unit_facts
#print axioms unit_no_map

end Lachesis.Realizable
