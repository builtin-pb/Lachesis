import Proofs.Kit.Sym
import Proofs.Kit.Separate

/-!
# A checked annotation past a failed line (D-UB)

`Prog.Undefined` counts the effects a thread issues past a line with no step (`Prog.Later`): the line passed
(`Prog.Past`) falls through or takes a successor some step of the line takes, and only registers some step of the line
changes take new values. In calm code whose guarded lines are branches or exits, the successors `next` already gives
describe such a state, so a passing check needs no new paths (`past_covers`): a register computation with no step has an
operand without a value, so its term has none; a load with no step reads no bytes `μ` names unless its whole access
fails to locate (`hμ`), so its terms have none; a branch with no step has an unset predicate, so `next` takes both
sides. Under the check, every state of a thread's issued records is described (`later_good`), a cut's by the cut's bank
(`cut_holds_later`).
-/

namespace Lachesis.Sym

open Lachesis.Prog

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R] {env : Env R L} {μ : Mem L} {σ : Nat → Nat} {B : Bank R}
  {s u : TState R}

/-- A calm instruction's step keeps the fault bit. -/
theorem calm_fault {i : Instr R} {c : Choice i} {r : StepOut L} {a b : TState R} (hi : i.calm = true)
    (h : Instr.step env a i c = some (r, b)) : b.fault = a.fault := by
  have fold : ∀ (l : List (R × Val × Nat)) (t : TState R),
      (l.foldl (fun t (d, _, n) => t.set d n) t).fault = t.fault := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons p l ih => intro t; rw [List.foldl_cons, ih]; rfl
  unfold Instr.calm at hi
  split at hi <;> try contradiction
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
  all_goals first | rfl | exact fold _ _

/-- **A step of a calm line that writes `ds`** goes to the next line and changes only `ds`. -/
theorem calm_line {g : Guard R} {i : Instr R} {ds : List R} {a b : TState R} {r : StepOut L}
    (hc : env.code[a.pc]? = some (g, i)) (hi : i.calm = true) (hw : writes i = some ds) (hv : Valid env a r b) :
    b.pc = a.pc + 1 ∧ ∀ x, x ∉ ds → b.regs x = a.regs x := by
  have hf := Valid.fault hv
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, c, h⟩ | ⟨-, -, rfl⟩
  · rcases step_frame hw h with hb | hb
    · rw [calm_fault hi h, hf] at hb; cases hb
    · exact hb
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- A step of a branch or an exit changes no register and goes to the next line or its target. -/
theorem jump_line {g : Guard R} {i : Instr R} {n : Nat} {a b : TState R} {r : StepOut L}
    (hc : env.code[a.pc]? = some (g, i)) (hi : (∃ t, i = .bra t ∧ n = t) ∨ i = .exit ∧ n = env.code.length)
    (hv : Valid env a r b) : b.regs = a.regs ∧ (b.pc = a.pc + 1 ∨ b.pc = n) := by
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, c, h⟩ | ⟨-, -, rfl⟩
  · rcases hi with ⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;>
      (obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inr rfl⟩)
  · exact ⟨rfl, .inl rfl⟩

/-- An unguarded calm load with its address set and its whole access located has a step. -/
theorem load_steps {i : Instr R} {w : Win} {k n : Nat} {ds : List R} {a : Src R}
    (hc : env.code[s.pc]? = some (none, i)) (hi : (∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global)
    (hf : s.fault = false) (ha : s.val env a = some n) (he : (env.elems w k ds.length n).isSome) :
    ∃ r b, Valid env s r b := by
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨cs, hcs⟩ : ∃ cs : List (Val × Nat), cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2 :=
    ⟨ds.map fun _ => (.num 0, 0), by simp, fun c hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; simp [Loaded]⟩
  have hg : (guard (cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2) : Option Unit) = some () := by
    simp only [guard, if_pos hcs]; rfl
  rcases hi with ⟨sem, rfl⟩ | ⟨rfl, rfl⟩
  · have h : (Lachesis.step env s none (.ld sem w k ds a) cs).isSome := by
      simp [Lachesis.step, hf, Guard.eval, Instr.step, loadStep, ha, hls, hg]
    obtain ⟨⟨r, b⟩, hrb⟩ := Option.isSome_iff_exists.1 h
    exact ⟨r, b, by unfold Valid; rw [hc]; exact ⟨cs, hrb⟩⟩
  · have h : (Lachesis.step env s none (.ldNc k ds a) cs).isSome := by
      simp [Lachesis.step, hf, Guard.eval, Instr.step, loadStep, ha, hls, hg]
    obtain ⟨⟨r, b⟩, hrb⟩ := Option.isSome_iff_exists.1 h
    exact ⟨r, b, by unfold Valid; rw [hc]; exact ⟨cs, hrb⟩⟩

/-- An unguarded register computation whose operands hold values PTX fixes the result of has a step. -/
theorem alu_steps {o : AluOp} {d : R} {xs : List (Src R)} {ns : List Nat}
    (hc : env.code[s.pc]? = some (none, .alu o d xs)) (hf : s.fault = false)
    (hx : xs.mapM (s.val env) = some ns) (hl : ns.length = o.arity) (hu : o.unspec ns = none) :
    ∃ r b, Valid env s r b := by
  have hlen : xs.length = o.arity := by rw [← hl]; exact (Front.mapM_getElem? hx).1.symm
  have h : (Lachesis.step env s none (.alu o d xs) (o.apply ns)).isSome := by
    simp [Lachesis.step, hf, Guard.eval, Instr.step, hx, hlen, AluOp.gives, hu]
  obtain ⟨⟨r, b⟩, hrb⟩ := Option.isSome_iff_exists.1 h
  exact ⟨r, b, by unfold Valid; rw [hc]; exact ⟨_, hrb⟩⟩

/-- A load's bank: each register it names a destination's term, the rest the bank's. -/
theorem load_fold_cases (w : Win) (k : Nat) (a : Term R) :
    ∀ (ds : List R) (j₀ : Nat) (B : Bank R) (r : R) (t : Term R),
      ((ds.zipIdx j₀).foldl (fun C (d, j) => C.learn d (some (.ld w k j a))) B) r = some t →
        (r ∉ ds ∧ B r = some t) ∨ ∃ j < ds.length, t = .ld w k (j₀ + j) a
  | [], _, _, _, _, h => .inl ⟨by simp, h⟩
  | d :: ds, j₀, B, r, t, h => by
    simp only [List.zipIdx_cons, List.foldl_cons] at h
    rcases load_fold_cases w k a ds (j₀ + 1) _ r t h with ⟨hr, hb⟩ | ⟨j, hj, rfl⟩
    · by_cases hrd : r = d
      · subst hrd
        simp only [Bank.learn, ↓reduceIte, Option.some.injEq] at hb
        exact .inr ⟨0, by simp, by rw [← hb, Nat.add_zero]⟩
      · simp only [Bank.learn, hrd, ↓reduceIte] at hb
        exact .inl ⟨by simp [hrd, hr], hb⟩
    · exact .inr ⟨j + 1, by simp; omega, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩

/-- **A load with no step** leaves its bank describing the state past it, where it changes only its destinations and
`μ` names an element's bytes only where the whole access locates. -/
theorem load_past {i : Instr R} {w : Win} {k : Nat} {ds : List R} {a : Src R}
    (hc : env.code[s.pc]? = some (none, i)) (hi : (∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global)
    (hf : s.fault = false) (hB : B.Holds env μ σ s) (hfr : ∀ x, x ∉ ds → u.regs x = s.regs x)
    (hμ : ∀ n j fp, j < ds.length → elemAt env w k j n = some fp → (μ fp).isSome → (env.elems w k ds.length n).isSome)
    (nov : ∀ r y, ¬Valid env s r y) : (B.load w k ds (B.val a)).Holds env μ σ u := by
  cases hv : B.val a with
  | none => exact hB.forget ds hfr
  | some τ =>
    intro r t m hr ht
    rcases load_fold_cases w k τ ds 0 B r t hr with ⟨hr', hb⟩ | ⟨j, hj, rfl⟩
    · rw [hfr r hr']; exact hB r t m hb ht
    · exfalso
      simp only [Term.eval, Option.bind_eq_some_iff, Nat.zero_add] at ht
      obtain ⟨n, hn', fp, hfp, hm⟩ := ht
      obtain ⟨r', b', hv'⟩ := load_steps hc hi hf (hB.val hv hn') (hμ n j fp hj hfp (by rw [hm]; rfl))
      exact nov r' b' hv'

/-- **A branch or an exit with no step** has an unset predicate, so `next` takes both its sides, and the state past it
keeps every register at one of them. -/
theorem jump_past {g : Guard R} {i : Instr R} {n : Nat} {ns : List (Succ R)} {Φ : List (Fact R)} {rs : List R}
    (hc : env.code[s.pc]? = some (g, i)) (hi : (∃ t, i = .bra t ∧ n = t) ∨ i = .exit ∧ n = env.code.length)
    (hf : s.fault = false) (nov : ∀ r y, ¬Valid env s r y)
    (hpc : u.pc = s.adv.pc ∨ ∃ a r b, a.pc = s.pc ∧ Valid env a r b ∧ u.pc = b.pc)
    (hu : u.regs = s.regs)
    (hB : B.Holds env μ σ s) (hΦ : ∀ g ∈ Φ, g.Holds env μ σ)
    (hn : next env.code rs s.pc B Φ = some ns) : Covers env μ σ ns u := by
  have hpc' : u.pc = s.pc + 1 ∨ u.pc = n := by
    rcases hpc with h | ⟨a, r, b, ha, hv, h⟩
    · exact .inl h
    · exact h ▸ ha ▸ (jump_line (by rw [ha]; exact hc) hi hv).2
  have hBu : B.Holds env μ σ u := fun r t m hr ht => by rw [hu]; exact hB r t m hr ht
  -- The line has a step wherever its guard has a value.
  have hge : g.eval env s = none := by
    cases he : g.eval env s with
    | none => rfl
    | some b =>
      exfalso
      rcases hi with ⟨t, rfl, -⟩ | ⟨rfl, -⟩
      · have h : (Lachesis.step env s g (.bra t) ()).isSome := by cases b <;> simp [Lachesis.step, hf, he, Instr.step]
        obtain ⟨⟨r, y⟩, hry⟩ := Option.isSome_iff_exists.1 h
        exact nov r y (by unfold Valid; rw [hc]; exact ⟨(), hry⟩)
      · have h : (Lachesis.step env s g .exit ()).isSome := by cases b <;> simp [Lachesis.step, hf, he, Instr.step]
        obtain ⟨⟨r, y⟩, hry⟩ := Option.isSome_iff_exists.1 h
        exact nov r y (by unfold Valid; rw [hc]; exact ⟨(), hry⟩)
  have hbg : B.guard g = none := by
    cases hb : B.guard g with
    | none => rfl
    | some b => rw [hB.guard hb] at hge; cases hge
  have facts : ∀ b, ∀ f ∈ Φ ++ B.learnt g b, f.Holds env μ σ := by
    intro b f hf'
    rcases List.mem_append.1 hf' with hf' | hf'
    · exact hΦ f hf'
    rcases g with _ | ⟨p, pos⟩
    · simp [Bank.learnt] at hf'
    · cases hp : B p with
      | none => simp [Bank.learnt, hp] at hf'
      | some τ =>
        simp only [Bank.learnt, hp, Option.map_some, Option.toList_some, List.mem_singleton] at hf'
        subst hf'
        refine sign_holds fun m hm => ?_
        exfalso
        simp [Guard.eval, TState.val, hB p τ m hp hm] at hge
  unfold next at hn
  rw [hc] at hn
  simp only [hbg] at hn
  rcases hi with ⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [take, Option.map_some, List.map_cons, List.map_nil, Option.some.injEq] at hn <;> subst hn <;>
    rcases hpc' with h | h
  all_goals apply add_covers
  all_goals first
    | exact .inr ⟨h, hBu, facts false⟩
    | exact .inl ⟨_, List.mem_singleton_self _, h, hBu, facts true⟩

/-- **Past a line with no step**, a state the bank describes, with the facts holding, lies at one of `next`'s
successors, which describes it: in calm code whose guarded lines are branches or exits, and where `μ` names an
element's bytes of a load only where the whole access locates. -/
theorem past_covers {ns : List (Succ R)} {Φ : List (Fact R)} {rs : List R}
    (hcalm : ∀ gi ∈ env.code, gi.2.calm = true)
    (hguard : ∀ p i, (some p, i) ∈ env.code → (∃ t, i = .bra t) ∨ i = .exit)
    (hμ : ∀ g i w k ds a, (g, i) ∈ env.code → ((∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global) →
      ∀ n j fp, j < ds.length → elemAt env w k j n = some fp → (μ fp).isSome → (env.elems w k ds.length n).isSome)
    (hf : s.fault = false) (no : NoStep env s) (hp : Past env s u)
    (hB : B.Holds env μ σ s) (hΦ : ∀ g ∈ Φ, g.Holds env μ σ)
    (hn : next env.code rs s.pc B Φ = some ns) : Covers env μ σ ns u := by
  obtain ⟨-, hpc, g, i, hc, -, hregs⟩ := hp
  have nov := no.2
  have hmem := List.mem_of_getElem? hc
  have hi : i.calm = true := hcalm _ hmem
  -- A line that writes: unguarded, to the next line, changing only what it writes.
  have writer : ∀ ds, writes i = some ds → g = none ∧ u.pc = s.pc + 1 ∧ ∀ x, x ∉ ds → u.regs x = s.regs x := by
    intro ds hw
    refine ⟨?_, ?_, fun x hx => by simpa [writes_dsts hw, hx] using hregs x⟩
    · rcases g with _ | p
      · rfl
      · rcases hguard p i hmem with ⟨t, rfl⟩ | rfl <;> simp [writes] at hw
    · rcases hpc with h | ⟨a, r, b, ha, hv, h⟩
      · exact h
      · exact h.trans ((calm_line (by rw [ha]; exact hc) hi hw hv).1.trans (by rw [ha]))
  -- The one successor of an unguarded writer, `B'`, covers `u` where it describes it.
  have single : ∀ ds B', writes i = some ds → take env.code.length s.pc B i = some [(s.pc + 1, B')] →
      B'.Holds env μ σ u → Covers env μ σ ns u := by
    intro ds B' hw ht hB'
    obtain ⟨rfl, hu, -⟩ := writer ds hw
    unfold next at hn
    rw [hc] at hn
    simp only [Bank.guard, ht, Option.map_some, List.map_cons, List.map_nil, Option.some.injEq] at hn
    subst hn
    exact ⟨_, List.mem_singleton_self _, hu, hB', hΦ⟩
  cases i
  all_goals try (simp [Instr.calm] at hi; done)
  -- Loads: their destinations' terms have no value.
  case ld sem w k ds a =>
    have hl : (∃ sem', Instr.ld sem w k ds a = .ld sem' w k ds a) ∨
        (Instr.ld sem w k ds a = .ldNc k ds a ∧ w = .sp .global) := .inl ⟨sem, rfl⟩
    obtain ⟨rfl, -, hfr⟩ := writer ds rfl
    exact single ds _ rfl rfl (load_past hc hl hf hB hfr (hμ _ _ _ _ _ _ hmem hl) nov)
  case ldNc k ds a =>
    have hl : (∃ sem', Instr.ldNc k ds a = .ld sem' (.sp .global) k ds a) ∨
        (Instr.ldNc k ds a = .ldNc k ds a ∧ (.sp .global : Win) = .sp .global) := .inr ⟨rfl, rfl⟩
    obtain ⟨rfl, -, hfr⟩ := writer ds rfl
    exact single ds _ rfl rfl (load_past hc hl hf hB hfr (hμ _ _ _ _ _ _ hmem hl) nov)
  -- Stores and approximate computations forget what they write.
  case st sem w k a xs =>
    obtain ⟨-, -, hfr⟩ := writer [] rfl
    exact single [] _ rfl rfl (hB.forget [] hfr)
  case approx f z d xs =>
    obtain ⟨-, -, hfr⟩ := writer [d] rfl
    exact single [d] _ rfl rfl (hB.forget [d] hfr)
  -- A register computation's term has no value.
  case alu o d xs =>
    obtain ⟨rfl, -, hfr⟩ := writer [d] rfl
    refine single [d] _ rfl rfl fun r t m hr ht => ?_
    by_cases hrd : r = d
    · subst hrd
      exfalso
      simp only [Bank.learn, ↓reduceIte, Option.bind_eq_some_iff] at hr
      obtain ⟨ts, hts, hcap⟩ := hr
      obtain ⟨-, rfl⟩ : _ ∧ mkOp o ts = t := by simpa [capped] using hcap
      rw [eval_mkOp] at ht
      simp only [Term.eval, Option.bind_eq_some_iff, evals_list] at ht
      obtain ⟨ns', hns', hm⟩ := ht
      split_ifs at hm with hcnd
      obtain ⟨r', b', hv'⟩ := alu_steps hc hf (hB.vals hts hns') hcnd.1 (Option.isNone_iff_eq_none.1 hcnd.2)
      exact nov r' b' hv'
    · simp only [Bank.learn, hrd, ↓reduceIte] at hr
      rw [hfr r (by simpa using hrd)]; exact hB r t m hr ht
  -- A branch or an exit with no step has an unset predicate, and `next` takes both sides.
  case bra t => exact jump_past hc (.inl ⟨t, rfl, rfl⟩) hf nov hpc (funext hregs) hB hΦ hn
  case exit => exact jump_past hc (.inr ⟨rfl, rfl⟩) hf nov hpc (funext hregs) hB hΦ hn


/-- A step of calm code leaves the fault bit clear. -/
theorem calm_valid_fault {s' : TState R} {r : StepOut L} (hcalm : ∀ gi ∈ env.code, gi.2.calm = true)
    (hv : Valid env s r s') : s'.fault = false := by
  have hf := Valid.fault hv
  unfold Valid at hv
  split at hv
  · rename_i g i hc
    rcases post_of_step hv with ⟨-, c, h⟩ | ⟨-, -, rfl⟩
    · rw [calm_fault (hcalm _ (List.mem_of_getElem? hc)) h, hf]
    · exact hf
  · exact hv.elim

variable {ini : R → Bool} {A : Ann R} {F : Nat}

/-- **Soundness past failures**: under a passing check, in calm code whose guarded lines are branches or exits and
where `μ` names a load's element only where its whole access locates, every state that steps or passes failed lines
(`Prog.Later`'s steps) reach from a good unfaulted state, their loads reading `μ`, is good and unfaulted. -/
theorem later_good (hi : ∀ r, ini r = true → (env.initial r).isSome) (hc : check env.code env.entry ini A F = true)
    (hcalm : ∀ gi ∈ env.code, gi.2.calm = true)
    (hguard : ∀ p i, (some p, i) ∈ env.code → (∃ t, i = .bra t) ∨ i = .exit)
    (hμ : ∀ g i w k ds a, (g, i) ∈ env.code → ((∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global) →
      ∀ n j fp, j < ds.length → elemAt env w k j n = some fp → (μ fp).isSome → (env.elems w k ds.length n).isSome) :
    ∀ {s rs z}, Good env μ ini A s → s.fault = false →
      RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) s rs z → Agree μ rs →
        Good env μ ini A z ∧ z.fault = false
  | _, [], _, hg, hf, h, _ => by cases h; exact ⟨hg, hf⟩
  | s, r :: rs, z, hg, hf, ⟨v, hv, h⟩, ha => by
    have ha1 : ∀ st ∈ r.own, ∀ x ∈ st, Agrees μ x := ha r (List.mem_cons_self ..)
    have ha2 : Agree μ rs := fun r' hr' => ha r' (List.mem_cons_of_mem _ hr')
    rcases hv with hv | ⟨no, -, hp⟩
    · exact later_good hi hc hcalm hguard hμ (good_step hi hc hg hv ha1) (calm_valid_fault hcalm hv) h ha2
    · refine later_good hi hc hcalm hguard hμ (good_covers hi hc hg hf
        fun σ B Φ ns hB hΦ hn => .inr (past_covers hcalm hguard hμ hf no hp hB hΦ hn)) ?_ h ha2
      rw [hp.1]
      rfl

/-- **At a cut**, a state of a thread's issued records (`Prog.Later`) whose loads read `μ` is described by the cut's
bank, and the cut's facts hold, under one valuation of its variables. -/
theorem cut_holds_later (hi : ∀ r, ini r = true → (env.initial r).isSome) (hc : check env.code env.entry ini A F = true)
    (hcalm : ∀ gi ∈ env.code, gi.2.calm = true)
    (hguard : ∀ p i, (some p, i) ∈ env.code → (∃ t, i = .bra t) ∨ i = .exit)
    (hμ : ∀ g i w k ds a, (g, i) ∈ env.code → ((∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global) →
      ∀ n j fp, j < ds.length → elemAt env w k j n = some fp → (μ fp).isSome → (env.elems w k ds.length n).isSome)
    {rs : List (StepOut L)}
    (g : RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) env.start rs s)
    (ha : Agree μ rs) {C : Cut R} (hC : A.cut s.pc = some C) :
    ∃ σ, (bankOf C.regs).Holds env μ σ s ∧ ∀ g ∈ C.facts, g.Holds env μ σ := by
  rcases later_good hi hc hcalm hguard hμ ((check_sound hi hc μ).start (fun _ h => by simp at h)) rfl g ha with
    ⟨h | ⟨σ, B, Φ, -, hB, hΦ, hcut, -⟩, hf⟩
  · simp [hf] at h
  · obtain ⟨rfl, rfl⟩ := hcut C hC
    exact ⟨σ, hB, hΦ⟩

#print axioms cut_holds_later

end Lachesis.Sym
