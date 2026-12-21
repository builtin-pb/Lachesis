import Proofs.Kit.Kit

/-!
# Dependencies of a unit

Every copy names a read of its own unit. An MMA issues only operands
and a possible result. In particular no signal in it needs to precede
a result. The only read-modify-writes are reductions and signals.
Their locations come from the ordinary address map, including at
each destination of a multicast.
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

set_option maxHeartbeats 2500000 in
theorem unit_facts (h : Valid env s r t) {bs} (hb : bs ∈ r.unit) :
    (∀ fp src, (⟨fp, .copy src⟩ : Access L Nat .unit) ∈ bs →
      ∃ fp' o v, bs[src]? = some ⟨fp', .read .weak (.feed o) v⟩) ∧
    (∀ d shape addr, Ev.issue (.mma d shape addr) ∈ r.own[0]?.getD [] → ∀ a ∈ bs, tier a ≤ 2) ∧
    (∀ fp a u o v, ⟨fp, .rmw a u o v⟩ ∈ bs → ∀ l ∈ fp, ∃ w n, env.locate w 1 n = some l) := by
  unfold Valid at h
  split at h
  swap
  · exact h.elim
  rename_i guard i line
  clear line
  replace h := post_of_step h
  rcases h with ⟨-,c,h⟩ | ⟨-,rfl,-⟩
  swap
  · cases hb
  cases i
  case cpBulk _ _ _ _ _ _ _ g =>
    obtain ⟨vm,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,mb,_,_,_,_,_,_,_,lm,_,_,hg,h⟩ := h
    cases vm <;> cases lm <;> simp at hg
    all_goals
      cases_type* And Exists
      subst_vars
      obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
      simp only [Option.bind_eq_some_iff,Option.some.injEq,Option.bind_none,Option.bind_some,Option.map_some,
        Option.toList_none,Option.toList_some,List.nil_append,List.length_nil,List.length_singleton] at hh
      cases_type* And Exists
      subst_vars
      refine ⟨?_, by cases mb <;> simp, ?_⟩
      · intro fp src hcopy
        split_ifs at hcopy ⊢ <;> simp at hcopy
        all_goals
          rcases hcopy with ⟨_,rfl⟩ | hc
          · exact ⟨_,_,_,rfl⟩
          subst_vars
          cases mb <;> cases g <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at *
      · intro fp a u o v hw
        split_ifs at hw <;> simp at hw
        all_goals
          subst_vars
          cases mb <;> cases g <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at *
          all_goals cases_type* And Exists; subst_vars
          all_goals exact located (by assumption)
  case tryCancel | commit | tcCp | mma =>
    try (change _ × _ at c; obtain ⟨_,_⟩ := c)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    try casesm* _ × _
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    cases_type* And Exists
    subst_vars
    refine ⟨by simp [Access.signal], ?_, ?_⟩
    · first
      | solve | simp
      | intro _ _ _ _ a ha
        rcases List.mem_append.mp ha with h | h
        · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp h
          exact Nat.zero_le _
        · split at h <;> simp at h
          subst a
          exact le_rfl
    · intro fp a u o v hw
      first
      | solve | simp at hw
      | solve
        | simp [Access.signal] at hw
          cases_type* And
          subst_vars
          exact located (by assumption)
  case cpReduce =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    refine ⟨?_, by simp, ?_⟩
    · intro fp src hcopy
      simp at hcopy
      obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) _ hcopy
      simp at hh
      simp [Option.bind_eq_some_iff] at hh
    · intro fp a u o v hw
      simp at hw
      obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) _ hw
      simp [Option.bind_eq_some_iff] at hh
      cases_type* And Exists
      subst_vars
      intro l hl
      exact located (by assumption) l (List.mem_of_mem_drop (List.mem_of_mem_take hl))
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    split_ifs at * <;> (try simp [Option.bind_eq_some_iff] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp_all
  case stAsync =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    refine ⟨by simp [Access.signal], by simp, ?_⟩
    intro fp a u o v hw
    simp [Access.signal] at hw
    cases_type* And
    subst_vars
    exact located (by assumption)
  case redAsync _ _ _ _ _ mb =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    refine ⟨by simp [Access.signal], by simp, ?_⟩
    intro fp a u o v hw
    cases mb <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at * <;>
      cases_type* And Exists Or <;> subst_vars <;> first
        | exact located (by assumption)
        | simp at *
    subst_vars
    exact located (by assumption)
  case bar f =>
    obtain ⟨_,_⟩ := c
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;>
      (have emp : r.unit = [] := meetStep_unit (by assumption); simp [emp] at hb)
  case mmaSync | alloc | dealloc | relinquish =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    have emp : r.unit = [] := by first | exact meetStep_unit (by assumption) | exact tcStep_unit (by assumption)
    simp [emp] at hb
  case trap => simp [Instr.step] at h
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp at hb
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp at hb
  case cpFenceProxy =>
    simp [Instr.step, meetStep, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp [Option.bind_eq_some_iff] at h) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp at hb
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp at h) <;> (try cases_type* And Exists) <;> (try subst_vars)
  all_goals simp at hb
  all_goals subst bs; simp [Access.signal]
  all_goals first
    | (rintro _ _ _ _ _ rfl _ _ _ _; exact located (by assumption))
    | exact located (by assumption)
    | exact located (by assumption) _ (by assumption)

theorem sourced (h : Valid env s r t) : r.Sourced :=
  fun _ hb _ _ _ hj => (unit_facts h hb).1 _ _ (List.mem_of_getElem? hj)

omit [DecidableEq R] in
/-- An MMA reads no map in memory: its operands are shared memory, Tensor Memory and the accumulator. -/
theorem mmaReads_no_map {x : Mma} {ss : List (Side L)} {h : Nat} {rs} (hr : env.mmaReads x ss h = some rs) (b ok) :
    ∀ p ∈ rs, p.2 ≠ .map b ok := by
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
    | (split <;> simp)
    | (rintro ⟨a, o⟩ hq
       obtain ⟨_,_,hh⟩ := mapM_mem (by assumption) _ hq
       simp only [Option.map_eq_some_iff] at hh
       obtain ⟨_,_,hh⟩ := hh
       cases hh
       simp)

set_option maxHeartbeats 2500000 in
/-- A unit reads a map in memory only at a tensor copy (`Instr.cpBulk` of a span other than `.bytes`) whose map operand
names no map the launch places (`Env.tmap`): no other line's step names a map operand. -/
theorem unit_no_map (h : Valid env s r t)
    (hc : ∀ g dw sw dst src sz mb cm gg, env.code[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm gg) →
      sz matches .bytes _ ∨ ∀ n, s.val env (if sw = .sp .global then src else dst) = some n → (env.tmap n).isSome)
    {bs} (hb : bs ∈ r.unit) : ∀ x ∈ bs, ∀ b ok, x.op.operand? ≠ some (.map b ok) := by
  unfold Valid at h
  split at h
  swap
  · exact h.elim
  rename_i guard i line
  replace h := post_of_step h
  rcases h with ⟨-,c,h⟩ | ⟨-,rfl,-⟩
  swap
  · cases hb
  cases i
  case cpBulk dw sw dst src sz mb cm g =>
    obtain ⟨vm,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨dv,hd,sv,hs,mb,_,_,_,_,_,_,_,lm,hlm,_,hg,h⟩ := h
    have hn : lm = none := by
      rcases hc _ _ _ _ _ _ _ _ _ line with hb' | hp
      · cases sz <;> simp at hb' hlm
        exact hlm.symm
      · have ht := hp (if sw = .sp .global then sv else dv) (by split <;> assumption)
        rw [← Option.not_isSome, ht] at hlm
        simp at hlm
        exact hlm.symm
    subst hn
    cases vm <;> simp at hg
    cases_type* And Exists
    subst_vars
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Option.bind_none,Option.bind_some,Option.map_some,
      Option.map_none, Option.toList_none,Option.toList_some,List.nil_append,List.length_nil] at hh
    cases_type* And Exists
    subst_vars
    intro x hx b ok
    split_ifs at hx <;> simp [Access.signal] at hx <;> (try rcases hx with rfl | rfl | hx) <;>
      (try cases_type* Or And Exists) <;> (try subst_vars) <;> simp [Op.operand?, Access.signal] at *
    all_goals
      cases mb <;> cases g <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at * <;>
        cases_type* And Exists <;> subst_vars <;> simp [Access.signal]
  case bar f =>
    obtain ⟨_,_⟩ := c
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;>
      (have emp : r.unit = [] := meetStep_unit (by assumption); simp [emp] at hb)
  case mmaSync | alloc | dealloc | relinquish =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    have emp : r.unit = [] := by first | exact meetStep_unit (by assumption) | exact tcStep_unit (by assumption)
    simp [emp] at hb
  case trap => simp [Instr.step] at h
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp at hb
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp at hb
  case cpFenceProxy =>
    simp [Instr.step, meetStep, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp [Option.bind_eq_some_iff] at h) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp at hb
  case tryCancel | commit | tcCp | mma =>
    try (change _ × _ at c; obtain ⟨_,_⟩ := c)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    try casesm* _ × _
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    cases_type* And Exists
    subst_vars
    all_goals simp [Access.signal, Op.operand?]
    all_goals
      rintro x (⟨a, o, v, hm, rfl⟩ | ⟨-, rfl⟩) b <;> simp
      exact ⟨mmaReads_no_map (by assumption) b false _ (List.of_mem_zip hm).1,
        mmaReads_no_map (by assumption) b true _ (List.of_mem_zip hm).1⟩
  case cpReduce =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    simp [Access.signal, Op.operand?]
    intro a ha b
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) _ ha
    simp [Option.bind_eq_some_iff] at hh
    cases_type* And Exists
    subst_vars
    simp
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    split_ifs at * <;> (try simp [Option.bind_eq_some_iff] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp_all [Op.operand?]
  case redAsync _ _ _ _ _ mb =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    simp [Access.signal, Op.operand?]
  case stAsync =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    intro x hx b ok
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp hx
      simp [Op.operand?]
    · obtain rfl := List.mem_singleton.mp hx
      simp [Access.signal, Op.operand?]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp at h) <;> (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try simp at hb)
  all_goals (try subst bs)
  all_goals simp [Access.signal, Op.operand?]
  all_goals (intros; subst_vars; simp [Op.operand?])

#print axioms unit_facts
#print axioms unit_no_map

end Lachesis.Realizable
