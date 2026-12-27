import Proofs.Kit.Facts

/-!
# Kernel proofs: one step of a line

A line's step is the model's `step`, which may have none (a fault, an unwritten operand, any condition `step` states).
Where it has one, `post_of_step` reads it: where the line's guard holds, its instruction's (`Instr.step`); where it
fails, no event and the next line. The tactics read a step off those definitions on the concrete line, so no
instruction has a case here:
* `kstep` (backward, below): after a valid step at a line, the record and state the instruction's step gave;
* `kprog` (forward, `Proofs/Kit/Kit.lean`): at a line whose registers were written, a valid step.
The forward direction needs a pick for each number a step leaves open (`Pick`); what it needs is stated once
(`exists_pick`, `exists_nat_lt`), and `simp` finds the rest from the step's own
conditions (a register computation's value from `AluOp.gives`, on the line's own operation).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}

/-- A written register's value. -/
theorem num_reg {x : R} {n : Nat} (h : s.regs x = some n) : s.num env (.reg x) = n := by
  simp [TState.num, TState.val, h]

/-- A natural number at width `w`: its remainder modulo `2 ^ w`. -/
@[simp] theorem ofInt_natCast (w n : Nat) : ofInt w (n : Int) = n % 2 ^ w := by
  simp only [ofInt]; norm_cast

/-- A written register's value as an address `[x]` (`[x+0]`, `Src.disp`): its value at the register's width `w`. -/
theorem num_disp {x : R} {n w : Nat} (h : s.regs x = some n) : s.num env (.disp x w 0) = n % 2 ^ w := by
  simp [TState.num, TState.val, h]

/-- A register can hold the number any read value gives (`Loaded`). -/
@[simp] theorem Loaded.exists (k : Nat) (v : Val) : ∃ n, Loaded k v n := ⟨_, Val.loads k v 0⟩

/-- Some pick's number has a property where some number has. -/
@[simp] theorem exists_pick {p : Nat → Prop} : (∃ pick : Pick, p (pick.num 0)) ↔ ∃ n, p n :=
  ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨n, h⟩ => ⟨.all n, h⟩⟩

namespace Float

open FloatLib.Floats.Formats.BinaryInterchange

theorem f32_ex_mod (w : Nat) (ftz : Bool) : f32.ex ftz (w % 2^32) = f32.ex ftz w := by
  have h : f32.model (w % 2^32) = f32.model w := by
    simp only [Fmt.model,show f32.low = 0 from rfl,pow_zero,Nat.div_one]
    exact Model.ofNatBits_toNatBits (Model.ofNatBits (fmt := f32.toFloatFormat) w)
  simp only [Fmt.ex,Fmt.decode,h]

end Float

/-- A one-element floating-point computation's lane (`AluOp.lanes`): the exact operation on each operand's low `f.bits`
bits, saturated where `.sat` is set, rounded once into `f`. -/
theorem AluOp.lanes_flt_one (o : Float.Arith) (f : Float.Fmt) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    (AluOp.flt o f 1 m ftz sat).lanes xs = some (f,
      [let x := o.eval m (xs.map (f.ex ftz))
       f.round m ftz false (if sat then x.sat else x)]) := by
  simp [AluOp.lanes, List.range_one]

/-- PTX gives a one-element floating-point computation its `AluOp.apply` value (where `f.canon * 2 ^ f.low`, the
canonical NaN above the format's low bits, is an `f.bits`-bit NaN of `f`): the rounded value, or that NaN where PTX
leaves the NaN open. -/
theorem AluOp.gives_flt_apply (o : Float.Arith) {f : Float.Fmt} (m : Float.Mode) (ftz sat : Bool) (xs : List Nat)
    (hc : f.canon * 2 ^ f.low < 2 ^ f.bits ∧ (f.model (f.canon * 2 ^ f.low)).isNaN = true) :
    (AluOp.flt o f 1 m ftz sat).gives xs ((AluOp.flt o f 1 m ftz sat).apply xs) = true := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  generalize (let x := o.eval m (xs.map (f.ex ftz))
    f.round m ftz false (if sat then x.sat else x)) = y at hl
  cases y with
  | none =>
    simp [AluOp.gives, AluOp.unspec, AluOp.apply, hl, bits, hc.1, Nat.mod_eq_of_lt hc.1, hc.2]
  | some r => simp [AluOp.gives, AluOp.unspec, hl]

/-- PTX gives a one-element `.f32` computation its `AluOp.apply` value. -/
theorem AluOp.gives_f32_apply (o : Float.Arith) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    (AluOp.flt o Float.f32 1 m ftz sat).gives xs ((AluOp.flt o Float.f32 1 m ftz sat).apply xs) = true :=
  AluOp.gives_flt_apply o m ftz sat xs (by decide)

/-- PTX gives a one-element `.f32` computation some value: its rounded one, or a NaN where it leaves the NaN open. -/
theorem AluOp.exists_gives_f32 (o : Float.Arith) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    ∃ n, (AluOp.flt o Float.f32 1 m ftz sat).gives xs n = true :=
  ⟨_, AluOp.gives_f32_apply o m ftz sat xs⟩

/-- Where a one-element floating-point computation rounds to `some r` (not an unspecified NaN), `r` is the one value
PTX gives (`AluOp.gives`). -/
theorem AluOp.gives_flt_some {o : Float.Arith} {f : Float.Fmt} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat}
    {r y : Nat}
    (hr : f.round m ftz false (if sat then (o.eval m (xs.map (f.ex ftz))).sat
           else o.eval m (xs.map (f.ex ftz))) = some r) :
    (AluOp.flt o f 1 m ftz sat).gives xs y = true ↔ y = r := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  dsimp only at hl
  rw [hr] at hl
  simp [AluOp.gives, AluOp.unspec, AluOp.apply, hl]

/-- Where a one-element floating-point computation rounds to `none` (an unspecified NaN), PTX gives every `f.bits`-bit
NaN of `f` (`AluOp.gives`). -/
theorem AluOp.gives_flt_none {o : Float.Arith} {f : Float.Fmt} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat}
    {y : Nat}
    (hr : f.round m ftz false (if sat then (o.eval m (xs.map (f.ex ftz))).sat
           else o.eval m (xs.map (f.ex ftz))) = none) :
    (AluOp.flt o f 1 m ftz sat).gives xs y = true ↔ y < 2 ^ f.bits ∧ (f.model y).isNaN = true := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  dsimp only at hl
  rw [hr] at hl
  simp [AluOp.gives, AluOp.unspec, hl, bits]
  intro h; rw [Nat.mod_eq_of_lt h]

/-- A rounded `.f32` value has 32 bits. -/
theorem Float.f32_round_lt {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat}
    (h : Float.f32.round m ftz sf x = some r) : r < 2 ^ 32 := by
  have hs : ∀ neg, Float.f32.sign neg ≤ 2 ^ 31 := by intro neg; cases neg <;> decide
  have hm : Float.f32.maxFin = 0x7F7FFFFF := by decide
  have hi : ∀ neg, Float.f32.inf neg = some (Float.f32.sign neg + 0x7F800000) := by intro neg; cases neg <;> decide
  have hl : Float.f32.low = 0 := rfl
  cases x with
  | nan c =>
    cases c <;> simp [Float.Fmt.round, show Float.f32.supportsNaN = true by decide, hl] at h; rw [← h]; decide
  | inf neg =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm, hl, pow_zero, mul_one, Option.map_id'] at h
    split at h <;> (simp only [Option.some.injEq] at h; omega)
  | num neg n d q =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm, hl, pow_zero, mul_one, Option.map_id'] at h
    split_ifs at h <;> (simp only [Option.some.injEq] at h; omega)

/-- Every value PTX gives a one-element `.f32` computation has 32 bits. -/
theorem AluOp.gives_f32_lt {o : Float.Arith} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat} {y : Nat}
    (h : (AluOp.flt o Float.f32 1 m ftz sat).gives xs y = true) : y < 2 ^ 32 := by
  cases hr : Float.f32.round m ftz false
      (if sat then (o.eval m (xs.map (Float.f32.ex ftz))).sat
       else o.eval m (xs.map (Float.f32.ex ftz))) with
  | none => exact ((AluOp.gives_flt_none hr).1 h).1
  | some r => rw [(AluOp.gives_flt_some hr).1 h]; exact Float.f32_round_lt hr

/-- A valid step of an unguarded register computation: no event, and its destination gets a value PTX gives
(`AluOp.gives`). -/
theorem valid_alu_gives {o : AluOp} {d : R} {srcs : List (Src R)}
    (hc : env.code[s.pc]? = some (none, .alu o d srcs)) (h : Valid env s r s') :
    r = ⟨[], []⟩ ∧ ∃ n, o.gives (srcs.map (s.num env)) n = true ∧ s' = (s.set d n).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  rw [← TState.map_num_of_mapM hw] at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨⟨-, hg⟩, rfl, rfl⟩ := h
  exact ⟨rfl, _, hg, rfl⟩

-- an operation on no floating-point value has no elements, its value `AluOp.apply`'s
attribute [simp] AluOp.lanes

/-- A number below a positive bound exists (`AluOp.any`'s value). -/
@[simp] theorem exists_nat_lt (n : Nat) : (∃ c, c < n) ↔ 0 < n := ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨0, h⟩⟩

-- proved by `simp`, not `rfl`: a `rfl` lemma rewrites a step's guard condition but not its `Decidable` instance, which
-- then blocks `Option.guard_eq_some'`
@[simp] theorem AluOp.apply_mov (x : Nat) : AluOp.apply .mov [x] = x := by simp [AluOp.apply]

/-- **A line's step, where it has one**: where its guard holds, its instruction's; where it fails, no event and the
next line. -/
theorem post_of_step {g : Guard R} {i : Instr R} (h : ∃ told pick, step env s told pick g i = some (r, s')) :
    (g.eval env s = some true ∧ ∃ told pick, Instr.step env s told pick i = some (r, s')) ∨
      (g.eval env s = some false ∧ r = ⟨[], []⟩ ∧ s' = s.adv) := by
  obtain ⟨told, pick, h⟩ := h
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  cases b
  · simp at h
    exact .inr ⟨hb, by aesop⟩
  · exact .inl ⟨hb, told, pick, by simpa using h⟩

/-- A copy's or commit's destinations without a mask: the one window (`Env.dests`). -/
@[simp] theorem Env.dests_none (w : Win) : env.dests w none = [(w, some)] := rfl

/-- **The stepping tactic.** `kstep hcode hpc hv [lemmas]` closes the goal after a valid step `hv` from the line
`hpc : s.pc = k` of a code `hcode : env.code = …`: it reads the line off the code, takes the step's record and state
from `post_of_step` (each case of a guard) and the model's `Instr.step` on the line's instruction, reading its
registers' values from the annotation's hypothesis `hA` (unfolded first, where there is one), substitutes them,
and closes each case by `simp_all` with `lemmas` (the annotation's definitions), then `aesop` (an existential's
witnesses from the hypotheses). A case left open stays a goal. -/
syntax "kstep " term:max term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| kstep $hcode $hpc $hv $[[$ls,*]]?) => do
    let ls := ls.getD ⟨#[]⟩
    let hA := Lean.mkIdent `hA
    `(tactic| (
      unfold Valid at $hv:term
      simp only [$hcode:term, $hpc:term, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, List.getElem?_nil, $ls,*] at $hv:term
      all_goals have hp := post_of_step $hv
      all_goals clear $hv:term
      all_goals try simp only [$ls,*] at $hA:ident
      all_goals try casesm* _ ∧ _, ∃ _, _
      all_goals try simp [Guard.eval, TState.val, Instr.step, loadStep, Env.elems_one, List.length_eq_one_iff, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, AluOp.gives, AluOp.unspec, AluOp.arity, *] at hp
      all_goals try simp only [$ls,*] at *
      all_goals casesm* _ ∨ _, _ ∧ _, ∃ _, _
      all_goals (subst_vars; try simp_all [AluOp.apply_mov, $ls,*])
      all_goals try aesop))

/-! ## Reading a matrix instruction's step

A rendezvous (`meetStep`), a `tcgen05` instruction's (`tcStep`, `tcIssue`), an MMA's and a `tcgen05.ld`'s step, read
off their definitions: the record and state where the checks hold, the failed meeting where they do not; and what an
MMA's write carries: its packed words (`bits_pack`), D's element at a row and column (`Mma.outs_get`). -/

section

variable {i : Instr R} {x : Nat} {told : Told} {pick : Pick} {P : Ev L → Prop}

/-- To check the thread events of a meeting, check the synchronization
and the remaining stages, and the failure. A failed meeting keeps only its offer. -/
theorem meetStep_own {ord ok : Bool} {rest : List (List (Ev L))} {so : Option (TState R)}
    (h : meetStep env s i x ord told pick rest so ok = some (r, s'))
    (sync : ∀ e ∈ (syncEvs env s (i.maskAt env s) x ord told).flatten, P e)
    (tail : ∀ e ∈ rest.flatten, P e) (fail : P .fail) : ∀ e ∈ r.own.flatten, P e := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  have base : ∀ e ∈ (if (MeetOk s told.ins && ok) = true then ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩
      else ⟨[[meetEv env s (i.maskAt env s) x told.ins]], []⟩ : StepOut L).own.flatten, P e := by
    split
    · intro e he
      rw [List.flatten_append] at he
      exact (List.mem_append.mp he).elim (sync e) (tail e)
    · intro e he
      simp at he
      exact sync e (by simp [he, syncEvs])
  have either : ∀ (b : Bool) (q : StepOut L), (∀ e ∈ q.own.flatten, P e) → ∀ e ∈ (if b then q else q.fail).own.flatten, P e := by
    rintro (_ | _) q hq e he
    · simp only [Bool.false_eq_true, if_false, StepOut.fail, List.flatten_append, List.mem_append] at he
      exact he.elim (hq e) fun he => by simp at he; exact he ▸ fail
    · exact hq e he
  exact either _ _ base

/-- The leader can add its allocator stages before the stages every lane takes. -/
theorem tcStep_own {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (h : tcStep env s i x told pick rest after = some (r, s'))
    (sync : ∀ e ∈ (syncEvs env s (i.maskAt env s) x false told).flatten, P e)
    (leader : ∀ xs, rest () = some xs → ∀ e ∈ xs.flatten, P e)
    (all : ∀ e ∈ after.flatten, P e) (fail : P .fail) : ∀ e ∈ r.own.flatten, P e := by
  simp only [tcStep] at h
  split at h
  · obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
    refine meetStep_own h sync (fun e he => ?_) fail
    rw [List.flatten_append] at he
    exact (List.mem_append.mp he).elim (leader xs hx e) (all e)
  · simp only [Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact meetStep_own h sync all fail

/-- A Tensor Memory load or store issues one unit before the rendezvous. -/
theorem tcIssue_events {c : AsyncOp} {bs : List (Access L Nat .unit)} {s0 : TState R}
    (h : tcIssue env s i x told pick c bs s0 = some (r, s'))
    (sync : ∀ e ∈ (syncEvs env s (i.maskAt env s) x false told).flatten, P e) (issue : P (.issue c)) (fail : P .fail) :
    (∀ e ∈ r.own.flatten, P e) ∧ r.unit = [bs] := by
  unfold tcIssue at h
  obtain ⟨⟨r', _⟩, hm, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨?_, rfl⟩
  intro e he
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at he
  rcases he with rfl | he
  · exact issue
  · exact meetStep_own hm sync (by simp) fail e he

end

/-- **A rendezvous step, read**: the meeting's checks hold, the record the meeting's events then `rest` and the state
`s0` one meeting on; or they fail, the meeting alone and the failure. -/
theorem meetStep_cases {s s0 s' : TState R} {i : Instr R} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {r : StepOut L} (h : meetStep env s i x ord told pick rest (some s0) ok = some (r, s')) :
    ((MeetOk s told.ins && ok) = true ∧ r = ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩ ∧
        s' = { s0 with meets := s.meets + 1 }.adv) ∨
    ((MeetOk s told.ins && ok) = false ∧ r = ⟨[[meetEv env s (i.maskAt env s) x told.ins], [.fail]], []⟩ ∧
        s' = { s.past env i pick with meets := s.meets + 1 }) := by
  obtain ⟨-, rfl, rfl⟩ := meetStep_read h
  cases hall : (MeetOk s told.ins && ok)
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩

/-- An allocator step (`tcStep`): the performing lane's stages `rest` exist, and the rendezvous with them, then the
stages `after` every lane takes. -/
theorem tcStep_cases {s s' : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev L)))}
    {after : List (List (Ev L))} {r : StepOut L} (h : tcStep env s i x told pick rest after = some (r, s'))
    (next : i.holds = false := by rfl) (no : i.dsts = [] := by rfl) : ∃ rs', (if env.leads then rest () else some []) = some rs' ∧
      (((MeetOk s told.ins && ArgOk x told.ins) = true ∧ r = ⟨syncEvs env s (i.maskAt env s) x false told ++ (rs' ++ after), []⟩ ∧
          s' = { s with meets := s.meets + 1 }.adv) ∨
        ((MeetOk s told.ins && ArgOk x told.ins) = false ∧ r = ⟨[[meetEv env s (i.maskAt env s) x told.ins], [.fail]], []⟩ ∧
          s' = { s with meets := s.meets + 1 }.adv)) := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs', hrs, h⟩ := h
    exact ⟨rs', hrs, by simpa [TState.past, next, no, TState.adv] using meetStep_cases h⟩
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨[], rfl, by simpa [TState.past, next, no, TState.adv] using meetStep_cases h⟩

/-- A `tcgen05.ld`'s or `st`'s step (`tcIssue`): its issue, then the rendezvous, its unit `u` either way. -/
theorem tcIssue_cases {s s0 s' : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick} {c : AsyncOp}
    {u : List (Access L Nat .unit)} {r : StepOut L} (h : tcIssue env s i x told pick c u s0 = some (r, s')) :
    ((MeetOk s told.ins && ArgOk x told.ins) = true ∧
        r = ⟨[.issue c] :: syncEvs env s (i.maskAt env s) x false told, [u]⟩ ∧ s' = { s0 with meets := s.meets + 1 }.adv) ∨
      ((MeetOk s told.ins && ArgOk x told.ins) = false ∧ r = ⟨[[.issue c], [meetEv env s (i.maskAt env s) x told.ins], [.fail]], [u]⟩ ∧
        s' = { s.past env i pick with meets := s.meets + 1 }) := by
  unfold tcIssue at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r', s''⟩, hm, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases meetStep_cases hm with ⟨ho, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩
  · exact .inl ⟨ho, by simp, rfl⟩
  · exact .inr ⟨ho, by simp, rfl⟩

omit [DecidableEq R] in
/-- **An MMA without scale factors** (`Instr.mma`'s `none`) has none (`Env.mmaOf`). -/
theorem mmaOf_plain {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)} {x : Mma}
    (h : env.mmaOf s k d o a aT b i ms none en = some x) : x.scales = none := by
  simp only [Env.mmaOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, rfl, _, -, _, -, _, -, _, -, rfl⟩ := h
  rfl

omit [DecidableEq R] in
/-- **An MMA's A and B** (`Env.mmaOf`): the values of their sources, A's when not in Tensor Memory. -/
theorem mmaOf_ab {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
    {sc : Option ((Src R × Nat) × (Src R × Nat))} {x : Mma} (h : env.mmaOf s k d o a aT b i ms sc en = some x) :
    ∃ av bv, s.val env a = some av ∧ s.val env b = some bv ∧ x.aTmem = aT.isSome ∧ (aT = none → x.a = av) ∧
      x.b = bv := by
  cases sc <;> simp only [Env.mmaOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  · obtain ⟨av, ha, _, -, _, -, _, _, ⟨rfl, rfl⟩, _, -, bv, hb, _, -, _, -, rfl⟩ := h
    exact ⟨av, bv, ha, hb, rfl, by rintro rfl; rfl, rfl⟩
  · obtain ⟨av, ha, _, -, _, _, _, _, -, _, -, _, -, _, _, ⟨rfl, rfl⟩, _, -, bv, hb, _, -, _, -, rfl⟩ := h
    exact ⟨av, bv, ha, hb, rfl, by rintro rfl; rfl, rfl⟩

/-- **A multiply's step** on what it is told and picks, for the multiply `x` the thread's registers give (`Env.mmaOf`),
where its form and arithmetic hold and its reads and D's cells exist: its record (one read per operand, one write of D's
cells, the words `Mma.outs` gives, a picked one where it leaves one open) and the next line. -/
theorem mmaStep_some {s : TState R} {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
    {sc : Option ((Src R × Nat) × (Src R × Nat))} {x : Mma} (hp : env.pair = none)
    (hx : env.mmaOf s k d o a aT b i ms sc en = some x) (hok : x.ok = true)
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith env.arch = some f)
    {rd : List (List L × AsyncOperand)} (hrd : env.mmaReads x = some rd) {ds : List L} (hds : env.mmaCells x = some ds)
    (told : Told) (pick : Pick) :
    Instr.step env s told pick (.mma k d o a aT b i ms sc en) =
      some (⟨[[.issue x.issue]],
        [rd.zipIdx.map (fun ((fp, op), j) => ⟨fp, .read .weak (.feed op) (told.unit 0 j)⟩) ++
          if ds.isEmpty then [] else [⟨ds, .write .weak (((x.outs f ((List.range rd.length).map (told.unit 0))).zipIdx.map
            fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32).foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩, s.adv) := by
  have hs : env.sides = some [.own] := by simp [Env.sides, hp]
  simp only [Instr.step, Option.bind_eq_bind, hx, hs, List.length_singleton, List.range_one,
    List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero, Side.own, guard, hok,
    ↓reduceIte, Option.pure_def, Option.bind_some, hf, hrd, hds]
  rfl

/-- **A multiply's step, read**, for the multiply `x` the thread's registers give: its form and arithmetic hold, its reads
and D's cells exist, and its record is `mmaStep_some`'s. -/
theorem mmaStep_cases {s s' : TState R} {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
    {sc : Option ((Src R × Nat) × (Src R × Nat))} {told : Told} {pick : Pick} {r : StepOut L} {x : Mma} (hp : env.pair = none)
    (hx : env.mmaOf s k d o a aT b i ms sc en = some x) (h : Instr.step env s told pick (.mma k d o a aT b i ms sc en) = some (r, s')) :
    x.ok ∧ ∃ f, x.arith env.arch = some f ∧ ∃ rd, env.mmaReads x = some rd ∧ ∃ ds, env.mmaCells x = some ds ∧
      r = ⟨[[.issue x.issue]],
        [rd.zipIdx.map (fun ((fp, op), j) => ⟨fp, .read .weak (.feed op) (told.unit 0 j)⟩) ++
          if ds.isEmpty then [] else [⟨ds, .write .weak (((x.outs f ((List.range rd.length).map (told.unit 0))).zipIdx.map
            fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32).foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩ ∧ s' = s.adv := by
  have hs : env.sides = some [.own] := by simp [Env.sides, hp]
  have h' := h
  simp only [Instr.step, Option.bind_eq_bind, hx, hs, Option.bind_some, List.length_singleton, Option.bind_eq_some_iff,
    guard, List.range_one, List.mapM_cons, List.getElem?_cons_zero, Side.own] at h'
  obtain ⟨_, hok, f, hf, us, ⟨_, ⟨rd, hrd, ds, hds, -⟩, -⟩, -⟩ := h'
  split at hok
  · rename_i ho
    rw [mmaStep_some hp hx ho hf hrd hds] at h
    cases h
    exact ⟨ho, f, hf, rd, hrd, ds, hds, rfl, rfl⟩
  · cases hok

/-- A Tensor Memory address with only the column offset. -/
theorem tmemAt_zero_row (a o : Nat) : tmemAt a 0 o = (a + o) % 2 ^ 32 := rfl

/-- **A `tcgen05.ld`'s step, read**: the cells at its address, and its issue and rendezvous (`tcIssue`) with the unit
reading them, each cell's value the unit's read of that place. -/
theorem tcLdStep_cases {s s' : TState R} {sh : TcShape} {pk : Bool} {ds : List R} {t : Src R} {o : Nat}
    {h : Nat} {told : Told} {pick : Pick} {r : StepOut L}
    (hv : Instr.step env s told pick (.tcLd sh pk ds t o h) = some (r, s')) :
    ∃ a, s.val env t = some a ∧ ∃ ls, env.tcCells sh pk ds.length ((a + o) % 2 ^ 32) h = some ls ∧
      tcIssue env s (.tcLd sh pk ds t o h) ((a + o) % 2 ^ 32) told pick .tcLd
        (ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩)
        ((ds.zip (tcPack pk ((List.range ls.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j)))).foldl
          (fun t (d, n) => t.set d n) s) = some (r, s') := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨a, ha, ls, hls, hv⟩ := hv
  exact ⟨a, ha, ls, hls, hv⟩

/-! ## Giving a matrix instruction's step

The converse readings, for progress: where the checks hold, the step a rendezvous, an allocator instruction, a
`tcgen05.ld` and an MMA have, from their definitions. -/

/-- **A line's valid step, given**: unguarded, the instruction's step. -/
theorem valid_of {i : Instr R} {told : Told} {pick : Pick} (hc : env.code[s.pc]? = some (none, i))
    (h : Instr.step env s told pick i = some (r, s')) : Valid env s r s' := by
  unfold Valid; rw [hc]
  exact ⟨told, pick, by rw [step_unguarded]; exact h⟩

/-- **A rendezvous step, given**: under a membermask that names the lane, with the meeting's checks holding, the meeting's events then `rest`,
one meeting on from `s0`. -/
theorem meetStep_some {s s0 : TState R} {i : Instr R} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))}
    (hm : (i.mask.bind (s.val env)).isSome) (hn : (i.maskAt env s).testBit env.lane) (hok : (MeetOk s told.ins && ok) = true) :
    meetStep env s i x ord told pick rest (some s0) ok =
      some (⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩, { s0 with meets := s.meets + 1 }.adv) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨m, hm, hv⟩ := Option.bind_eq_some_iff.1 hv
  have e : i.maskAt env s = v % 2 ^ 32 := by simp [Instr.maskAt, hm, hv]
  rw [e] at hn ⊢
  simp only [meetStep, hm, hv, hn, hok, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]
  rfl

/-- **An allocator step, given** (`tcStep`): the performing lane's stages `rs'`, the meeting's checks holding. -/
theorem tcStep_some {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev L)))}
    {after rs' : List (List (Ev L))} (hrs : (if env.leads then rest () else some []) = some rs')
    (hm : (i.mask.bind (s.val env)).isSome) (hn : (i.maskAt env s).testBit env.lane) (hok : (MeetOk s told.ins && ArgOk x told.ins) = true) :
    tcStep env s i x told pick rest after =
      some (⟨syncEvs env s (i.maskAt env s) x false told ++ (rs' ++ after), []⟩, { s with meets := s.meets + 1 }.adv) := by
  unfold tcStep
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte] at hrs ⊢
    simp only [hrs, Option.bind_eq_bind, Option.bind_some]
    exact meetStep_some hm hn hok
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrs ⊢
    subst hrs
    simp only [Option.bind_eq_bind, Option.bind_some, List.nil_append]
    exact meetStep_some hm hn hok

/-- **A `tcgen05.ld`'s step, given**: its address register `a`, its cells, the meeting's checks holding at its address. -/
theorem tcLdStep_some {s : TState R} {sh : TcShape} {pk : Bool} {ds : List R} {t : Src R} {o h a : Nat} {told : Told}
    {ls : List L} (ht : s.val env t = some a) (hls : env.tcCells sh pk ds.length ((a + o) % 2 ^ 32) h = some ls)
    (hok : (MeetOk s told.ins && ArgOk ((a + o) % 2 ^ 32) told.ins) = true) (pick : Pick) :
    ∃ s', Instr.step env s told pick (.tcLd sh pk ds t o h) =
      some (⟨[.issue .tcLd] :: syncEvs env s full ((a + o) % 2 ^ 32) false told,
        [ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩]⟩, s') := by
  simp only [Instr.step, Option.bind_eq_bind, ht, tmemAt_zero_row, hls, Option.bind_some, tcIssue]
  rw [meetStep_some (i := .tcLd sh pk ds t o h) rfl (names_full rfl) hok]
  exact ⟨_, rfl⟩

/-- **The `jj`th 32-bit slice of words packed 32 bits apiece is the `jj`th word** (an MMA's one write of D, `Step`). -/
theorem bits_pack : ∀ (ws : List Nat), (∀ w ∈ ws, w < 2 ^ 32) → ∀ (jj w : Nat), ws[jj]? = some w →
    bits (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) (32 * jj) 32 = w
  | [], _, _, _, h => by simp at h
  | w0 :: ws, hb, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [bits, List.foldr_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb _ (by simp))]
  | w0 :: ws, hb, jj + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := bits_pack ws (fun w hw => hb w (by simp [hw])) jj w h
    simp only [bits, List.foldr_cons] at ih ⊢
    generalize List.foldr (fun w acc => w + 2 ^ 32 * acc) 0 ws = F at ih ⊢
    have hF : (w0 + 2 ^ 32 * F) / 2 ^ 32 = F := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt (hb w0 (by simp)), Nat.zero_add]
    rw [show 32 * (jj + 1) = 32 + 32 * jj by omega, pow_add, ← Nat.div_div_eq_div_mul, hF, ih]

/-- **The flattening of lists of length `n`, at `n·r + c`**, is list `r`'s element `c`. -/
theorem flatten_getElem? {β : Type} {n : Nat} : ∀ {zs : List (List β)}, (∀ z ∈ zs, z.length = n) → ∀ {r c : Nat},
    c < n → zs.flatten[n * r + c]? = (zs[r]?).bind (·[c]?)
  | [], _, r, c, _ => by simp
  | z :: zs, hl, 0, c, hc => by
    simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some]
    rw [List.getElem?_append_left (by rw [hl z (by simp)]; exact hc)]
  | z :: zs, hl, r + 1, c, hc => by
    simp only [List.flatten_cons, List.getElem?_cons_succ]
    have hz := hl z (by simp)
    rw [Nat.mul_succ, List.getElem?_append_right (by rw [hz]; omega), hz,
      show n * r + n + c - n = n * r + c by omega]
    exact flatten_getElem? (fun z' hz' => hl z' (by simp [hz'])) hc

/-- **An element of D a unit writes** is a row of its CTA's share, a column, and an enabled lane. -/
theorem Mma.mem_cells {x : Mma} {k h r n : Nat} :
    (r, n) ∈ x.cells k h ↔ r < x.m / k ∧ n < x.n ∧ x.on h (tmemLane x.d + (x.dAt r n k).1) = true := by
  simp only [Mma.cells, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, n', ⟨hn, ho⟩, rfl, rfl⟩
    exact ⟨hr, hn, ho⟩
  · rintro ⟨hr, hn, ho⟩
    exact ⟨r, hr, n, ⟨hn, ho⟩, rfl, rfl⟩

/-- **A unit writes each element of D at most once.** -/
theorem Mma.cells_nodup (x : Mma) (k h : Nat) : (x.cells k h).Nodup := by
  unfold Mma.cells
  refine List.nodup_flatMap.2 ⟨fun r _ => (List.nodup_range.filter _).map fun _ _ e => (Prod.mk.inj e).2, ?_⟩
  refine List.nodup_range.imp fun {a b} ne => List.disjoint_left.2 fun {p} ha hb => ne ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, _, e⟩ := List.mem_map.1 hb
  exact (Prod.mk.inj e).1.symm

/-- **Without a mask** a unit writes every element of its CTA's rows, row by row. -/
theorem Mma.cells_of_masks {x : Mma} (hm : x.masks = []) (k h : Nat) :
    x.cells k h = (List.range (x.m / k)).flatMap fun r => (List.range x.n).map (r, ·) := by
  simp [Mma.cells, Mma.on, hm]

/-- **Mapping a flattened list** maps each part, then flattens. -/
theorem flatten_mapM {α β γ : Type} {xs : List α} {f : α → List β} {g : β → Option γ} :
    (xs.mapM fun x => (f x).mapM g).map List.flatten = (xs.flatMap f).mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.flatMap_cons,List.mapM_append,← ih]
    cases (f x).mapM g <;> cases xs.mapM (fun x => (f x).mapM g) <;> rfl

/-- **Without a mask**, the cells a single CTA's MMA writes are its rows' cells, row by row. -/
theorem Env.mmaCells_of_masks {x : Mma} (hm : x.masks = []) (tm : L → Option L) :
    env.mmaCells x tm = ((List.range x.m).mapM fun r => (List.range x.n).mapM fun n => do
      tm (← env.locate (.sp .tmem) 1 (tmemAt x.d (x.dAt r n).1 (x.dAt r n).2))).map List.flatten := by
  unfold Env.mmaCells
  rw [Mma.cells_of_masks hm, Nat.div_one, ← flatten_mapM]
  simp only [List.mapM_map]
  rfl

/-- **Without a mask**, what a single CTA's unit writes at `N·r + c` is row `r`'s column `c`. -/
theorem Mma.cells_get {x : Mma} (hm : x.masks = []) {r c : Nat} (hr : r < x.m) (hc : c < x.n) :
    x.cells[x.n * r + c]? = some (r, c) := by
  rw [Mma.cells_of_masks hm, List.flatMap_def,
    flatten_getElem? (n := x.n) (fun z hz => by rcases List.mem_map.1 hz with ⟨_, _, rfl⟩; simp) hc]
  simp [List.getElem?_range hr, List.getElem?_range hc]

/-- A kind without block scaling has elements of one width. -/
theorem MmaKind.width_unscaled {k : MmaKind} (h : k.block = none) (c : Nat) : k.width c = k.bits := by
  unfold MmaKind.width MmaKind.elt
  cases k <;> simp only [MmaKind.block, reduceCtorEq] at h <;> split <;> first | rfl | contradiction

/-- A kind without block scaling has no padding in its rows. -/
theorem MmaKind.filled {k : MmaKind} (h : k.block = none) (c n : Nat) :
    ((List.range n).filter fun i => i * k.bytes % 16 * k.bits < 16 * k.width c) = List.range n := by
  rw [MmaKind.width_unscaled h]
  exact List.filter_eq_self.mpr fun i _ => decide_eq_true
    (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by cases k <;> decide))

/-- An MMA without scale factors is of such a kind. -/
theorem Mma.unscaled {x : Mma} {k : Nat} (ok : x.ok k) (h : x.scales = none) : x.kind.block = none := by
  simp only [Mma.ok, Bool.and_eq_true] at ok
  have := ok.2
  cases hb : x.kind.block <;> simp [hb, h] at this ⊢

/-- **A single CTA's MMA D element at row `r`, column `c`**, without accumulation and without a mask:
`f` on A's row (`r` in shared memory and the D lane in Tensor Memory) and B's column `c`, each cut from the value read. -/
theorem Mma.outs_get {x : Mma}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    {vs : List Val} {vA vB r c : Nat} {ea eb : { xs : List Nat // xs.length = x.kind.k }} (hacc : x.accumulate = false)
    (hmask : x.masks = []) (hsc : x.scales = none) (hk : x.kind.block = none)
    (hA : vs[0]? = some (.num vA)) (hB : vs[1]? = some (.num vB))
    (hr : r < x.m) (hc : c < x.n)
    (hea : ea.1 = (List.range x.kind.k).map fun k => bits (vA / 2 ^ (x.kind.k * x.kind.bits * x.aRow r c 1) %
      2 ^ (x.kind.k * x.kind.bits)) (x.kind.bits * k) x.kind.bits)
    (heb : eb.1 = (List.range x.kind.k).map fun k => bits (vB / 2 ^ (x.kind.k * x.kind.bits * c) %
      2 ^ (x.kind.k * x.kind.bits)) (x.kind.bits * k) x.kind.bits) :
    (x.outs f vs)[x.n * r + c]? = some (f [] [] ea eb 0) := by
  obtain ⟨la, pa⟩ := ea
  obtain ⟨lb, pb⟩ := eb
  dsimp only at hea heb
  subst hea heb
  unfold Mma.outs
  rw [List.getElem?_map, List.getElem?_zipIdx, Mma.cells_get hmask hr hc]
  simp only [MmaKind.width_unscaled hk, Option.map_some, Nat.zero_add, hacc, hA, hB, hsc, Bool.false_eq_true, ↓reduceIte, Nat.div_one,
    Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, Nat.add_zero, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **A `W`-bit cut, then a `b`-bit slice inside it at `a`**, is the slice of the whole. -/
theorem bits_mod (x W a b : Nat) (h : a + b ≤ W) : x % 2 ^ W / 2 ^ a % 2 ^ b = x / 2 ^ a % 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < b
  · have : i + a < W := by omega
    simp [hi, this]
  · simp [hi]

/-- **A 16-bit slice at byte `p`** is bytes `p` and `p + 1`. -/
theorem half_bytes (x p : Nat) : x / 2 ^ (8 * p) % 2 ^ 16 = x / 256 ^ p % 256 + 256 * (x / 256 ^ (p + 1) % 256) := by
  rw [show (2 : Nat) ^ 16 = 256 * 256 from rfl, Nat.mod_mul, Nat.pow_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-! ## An MMA's words

What the converse readings need of the MMA's write: every D element its arithmetic gives is a 32-bit word. -/

/-- An element of a list zipped with its own image under `g`: `g` of its first. -/
theorem mem_zip_map {α β : Type} {l : List α} {g : α → β} {p : α} {v : β} (h : (p, v) ∈ l.zip (l.map g)) :
    v = g p := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact ih h

/-- An `f32` rounding gives a 32-bit word: a finite value's bits, or an infinity's. -/
theorem roundD_f32 {sat : Bool} {s q : Int} {v : Nat} (h : Numerics.roundD sat Float.f32 s q = some v) :
    v < 2 ^ 32 := by
  have hm : Float.f32.maxFin = 2139095039 := by decide +kernel
  have hs : ∀ n, Float.f32.sign n ≤ 2147483648 := by intro n; cases n <;> decide +kernel
  have hi : ∀ n, (Float.f32.inf n).all (· < 2 ^ 32) = true := by intro n; cases n <;> decide +kernel
  simp only [Numerics.roundD] at h
  rw [hm] at h
  rw [show (2 : ℕ) ^ 32 = 4294967296 from rfl]
  split_ifs at h
  all_goals (try (simp only [Option.some.injEq] at h; subst h))
  all_goals first
    | omega
    | (have := hs (decide (s < 0)); omega)
    | (have := hi (decide (s < 0)); rw [h] at this; simpa using this)

/-- An `.s32` rounding gives a 32-bit word: the sum limited or wrapped. -/
theorem roundD_s32 {sat : Bool} {s q : Int} {v : Nat} (h : Numerics.roundD sat Numerics.s32 s q = some v) :
    v < 2 ^ 32 := by
  simp only [Numerics.roundD, Numerics.s32, Option.some.injEq] at h
  subst h
  omega

/-- A fold whose every step stays below `B`, from below `B`, ends below it. -/
theorem foldlM_lt {α : Type} {g : Nat → α → Option Nat} {B : Nat} (hg : ∀ c x v, g c x = some v → v < B) :
    ∀ {l : List α} {c v : Nat}, c < B → l.foldlM g c = some v → v < B
  | [], c, v, hc, h => by simp at h; omega
  | x :: l, c, v, hc, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c', hc', h⟩ := h
    exact foldlM_lt hg (hg c x c' hc') h

/-- A D element with an `f32` or `.s32` D is a 32-bit word (`Numerics.dot`: every chunk rounds into D's format), from
a 32-bit C element. -/
theorem dot_lt {K : Numerics.Key} (hK : K.d = Float.f32 ∨ K.d = Numerics.s32) {p : Numerics.Arch} {sa sb : List Nat}
    {a b : { xs : List Nat // xs.length = K.k }} {c v : Nat} (hc : c < 2 ^ 32)
    (hv : Numerics.dot K p sa sb a b c = some v) : v < 2 ^ 32 := by
  unfold Numerics.dot at hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨ps, -, ts, -, hv⟩ := hv
  refine foldlM_lt (fun c' y v' hv' => ?_) hc hv
  unfold Numerics.addChunk at hv'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
  obtain ⟨dc, -, hv'⟩ := hv'
  rcases hK with hK | hK <;> rw [hK] at hv'
  · exact roundD_f32 hv'
  · exact roundD_s32 hv'

/-- A path `Key.check` finds is in `Numerics.paths`. -/
theorem paths_mem {x : Numerics.Key} {o : Numerics.Op} (h : Numerics.paths.lookup x = some o) :
    (x, o) ∈ Numerics.paths := by
  obtain ⟨_, _, hl, -⟩ := List.lookup_eq_some_iff.1 h
  rw [hl]
  simp

/-- The paths `dot` does not compute are `mma.sync`'s (`fmaChain`, `fp8Sync`). -/
private theorem paths_lowered : ∀ e ∈ Numerics.paths,
    (match e.2 with | .fdpa _ => true | _ => false) || e.1.instr != .tc := by
  decide +kernel

/-- A measured `tcgen05.mma` path's function is `Numerics.dot` (`Key.check`). -/
theorem check_dot {K : Numerics.Key} (hi : K.instr = .tc)
    {g : List Nat → List Nat → (a b : { xs : List Nat // xs.length = K.k }) → Nat → Option Nat}
    (h : K.check = .ok g) : ∃ p, g = Numerics.dot K p := by
  unfold Numerics.Key.check at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  all_goals first
    | (cases h; done)
    | (rename_i hp
       have hl := paths_lowered _ (paths_mem hp)
       simp [hi] at hl)

/-- **An MMA's D element is a 32-bit word** (`Mma.arith`: D's format is `.f32` or `.s32` on every path it gives), from
a 32-bit C element. -/
theorem arith_lt {x : Mma} {arch : Nat}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (h : x.arith arch = some f) {sa sb : List Nat} {a b : { xs : List Nat // xs.length = x.kind.k }} {c v : Nat}
    (hc : c < 2 ^ 32) (hv : f sa sb a b c = some v) : v < 2 ^ 32 := by
  unfold Mma.arith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Except.toOption] at h
  obtain ⟨ea, -, eb, -, d, hd, sc, -, h⟩ := h
  split at h
  · rename_i g hk
    cases h
    obtain ⟨p, rfl⟩ := check_dot rfl hk
    refine dot_lt ?_ hc hv
    split_ifs at hd <;> simp only [Option.some.injEq] at hd <;> subst hd <;> simp
  · cases h

/-- A product result fits in a 32-bit word. When the multiply
accumulates, its input is a 32-bit slice of the packed read. -/
theorem Mma.word_of_out {x : Mma} {arch : Nat}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) {vs : List Val} {k i v : Nat} (h : some v ∈ x.outs f vs k i) :
    v < 2 ^ 32 := by
  unfold Mma.outs at h
  simp only [List.mem_map] at h
  obtain ⟨⟨⟨_,_⟩,_⟩,_,h⟩ := h
  dsimp only at h
  cases ha : x.accumulate with
  | false =>
    simp only [ha,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,h⟩ := h
    exact arith_lt hf (by simp) h
  | true =>
    simp only [ha,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,c,hc,h⟩ := h
    refine arith_lt hf ?_ h
    rename_i z hz
    cases z
    all_goals simp only [Val.part,Option.some.injEq,reduceCtorEq] at hc
    all_goals subst c; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Every product has legal result words, for any number of CTAs.
Choose the measured value when it is defined and zero otherwise. -/
theorem Mma.words {x : Mma} {arch : Nat}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) (vs : List Val) (k : Nat) (i : Nat := 0) :
    ∀ p ∈ (x.outs f vs k i).zip ((x.outs f vs k i).map (·.getD 0)),
      p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
  rintro ⟨e,w⟩ hp
  obtain rfl : w = e.getD 0 := mem_zip_map (g := fun v : Option Nat => v.getD 0) hp
  cases e with
  | none => simp
  | some v => exact ⟨Mma.word_of_out hf (List.of_mem_zip hp).1, by simp⟩

#print axioms Mma.words

end Lachesis
