import Proofs.Kit.Warp.Transfer

/-!
# Two lanes of a warp under the warp-uniformity certificate

The kernel-independent core of `meet_sites`: two lanes of a warp (`Mates`: one code, one shared window, one choice
of leaders, one meeting word per membermask and count) whose runs start in agreement (`WSync`) make their meetings at one word at one line, with
one operand (assuming deallocation addresses agree) where the line compares operands (`lanes`).

**The induction** (`lanes`) is over the two runs' combined length. Its invariant `WSync` asks the two states to have
made as many meetings, to agree in every register outside its certified bits (`RAgree`), and to be headed for one line
`j` (`Cert.inRegion`: at `j`, convergent; inside the region joining at `j`; or past the code). A lane inside a region
steps alone: the check gives it no meeting, no write to a certified register, and a successor still headed for `j`
(`region_step`). Two lanes both at convergent lines are both at `j`, so at one line; they step together, meet at one
word with one operand (`argU`), and stay in agreement (`keeps`), headed for one line again (`conv_step`). A meeting a
lane makes later is at a later count, so it never pairs with a mate's earlier one (`meets_ge`).

**What one step gives** (`StepFacts`), read off every arm of `Instr.step`: its meetings are the line's, at the lane's
count, offering the line and the operand `argOf` names; it counts one meeting exactly where the line meets and writes no
register `Instr.dsts` omits; and a step whose line does not fail goes where `nextPc` says. Only the last record of a run
that meets may say that its line failed (`MeetIn.quiet`).
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {L : Type} [DecidableEq L]

/-! ## Agreement through a step -/

/-- **The `.param` premise at a step** (`param_reads`): read `j` of a `.param` load of `k`-byte elements (`k ≠ 0`) from
address `x` returns a number equal to `PV k x j` at the read's width, one function for every lane. -/
def ParamOk (PV : Nat → Nat → Nat → Nat) (env : Env Reg L) (s : TState Reg) (r : StepOut L) : Prop :=
  ∀ g sem k ds a, env.code[s.pc]? = some (g, .ld sem (.sp .param) k ds a) → k ≠ 0 → ∀ j v, ReadAt r j v →
    ∃ x y, s.val env a = some x ∧ v = .num y ∧ y % 2 ^ (8 * k) = PV k x j

/-- A run whose every step `P` accepts at the state it steps from. -/
def RunP (env : Env Reg L) (P : TState Reg → StepOut L → Prop) : TState Reg → List (StepOut L) → TState Reg → Prop
  | s, [], s' => s' = s
  | s, r :: rs, s'' => ∃ s', Valid env s r s' ∧ P s r ∧ RunP env P s' rs s''

theorem RunP.run {env : Env Reg L} {P : TState Reg → StepOut L → Prop} :
    ∀ {s : TState Reg} {rs : List (StepOut L)} {t : TState Reg}, RunP env P s rs t → Run env s rs t
  | _, [], _, h => h
  | _, _ :: _, _, ⟨s', hv, _, h⟩ => ⟨s', hv, h.run⟩

/-- **A convergent line's step keeps the lanes in agreement**: both lanes at line `(g, i)`, convergent, where the
local check holds, with as many meetings made, their meetings reading one instance and their `.param` reads
the launch's bytes. -/
theorem keeps {C : Cert} {paramU : Bool} {n p : Nat} {g : Guard Reg} {i : Instr Reg}
    (hl : C.line paramU n p g i = true) (hcv : C.cv p = true) {env env' : Env Reg L} (hm : Mates env env')
    {s s' s1 s1' : TState Reg} {r r' : StepOut L} (hp : s.pc = p) (hp' : s'.pc = p) (hmeets : s.meets = s'.meets)
    (hA : RAgree C s s') (hc : env.code[p]? = some (g, i))
    (hv : Valid env s r s1) (hv' : Valid env' s' r' s1') (hf : r.fails = false) (hf' : r'.fails = false)
    (hI : ∀ l o o' ins ins', MeetR r l o ins → MeetR r' l o' ins' → ins = ins') {PV : Nat → Nat → Nat → Nat}
    (hPV : ParamOk PV env s r) (hPV' : ParamOk PV env' s' r') :
    RAgree C s1 s1' := by
  have hc' : env'.code[s'.pc]? = some (g, i) := by rw [hp', hm.code, hc]
  have hcs : env.code[s.pc]? = some (g, i) := by rw [hp, hc]
  obtain ⟨g1, i1, hc1, hF⟩ := stepFacts hv
  obtain ⟨g2, i2, hc2, hF'⟩ := stepFacts hv'
  rw [hcs] at hc1; rw [hc'] at hc2
  simp only [Option.some.injEq, Prod.mk.injEq] at hc1 hc2
  obtain ⟨e1, e2⟩ := hc1
  obtain ⟨e3, e4⟩ := hc2
  subst g1 i1 g2 i2
  intro x
  by_cases hx : x ∈ Instr.dsts i
  swap
  · rw [hF.regs x hx, hF'.regs x hx]; exact hA x
  cases hM : C.M x with
  | none => trivial
  | some m =>
    simp only [Cert.line, hcv, ite_true, Bool.and_eq_true, List.all_eq_true] at hl
    have hw : C.guardU g = true ∧ maskLE (C.outM paramU i x) (some m) = true := by
      simpa [hM] using hl.1.2 x hx
    obtain ⟨hg, hle⟩ := hw
    have hge := guard_eq (env := env) (env' := env') hA hg
    unfold Valid at hv hv'
    rw [hcs] at hv; rw [hc'] at hv'
    dsimp only at hv hv'
    rcases post_of_step hv with ⟨hg1, _, _, h1⟩ | ⟨hg1, -, rfl⟩ <;>
      rcases post_of_step hv' with ⟨hg2, _, _, h2⟩ | ⟨hg2, -, rfl⟩
    · have hμ := maskAt_eq hm.window hA (i := i) fun m hi => by
        have := hl.1.1
        simp only [hi, Option.all_some, Bool.and_eq_true] at this
        exact this.1.2
      have hI' : ∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' → ins = ins' := by
        intro l l' o o' ins ins' h h'
        have e1 := (hF.meet l o ins h).2.2.1
        have e2 := (hF'.meet l' o' ins' h').2.2.1
        rw [hm.meet, ← hmeets, ← hμ, ← e1] at e2
        subst l'
        exact hI l o o' ins ins' h h'
      have hP : ∀ sem k ds a, i = .ld sem (.sp .param) k ds a → ∀ j v v', ReadAt r j v → ReadAt r' j v' →
          ∃ n n', v = .num n ∧ v' = .num n' ∧ n % 2 ^ (8 * k) = n' % 2 ^ (8 * k) := by
        rintro sem k ds a rfl j v v' h1 h2
        have ha : k ≠ 0 ∧ C.srcU a = true := by
          by_contra hna
          simp only [not_and_or, Bool.not_eq_true] at hna
          rcases hna with hna | hna <;> simp_all [Cert.outM, maskLE]
        obtain ⟨y, n, hy, rfl, hn⟩ := hPV g sem k ds a hcs ha.1 j v h1
        obtain ⟨y', n', hy', rfl, hn'⟩ := hPV' g sem k ds a hc' ha.1 j v' h2
        have := val_eq hm.window hA ha.2
        rw [hy, hy'] at this
        cases this
        exact ⟨n, n', rfl, rfl, hn.trans hn'.symm⟩
      exact Agree.mono hle (transfer hm hA hμ h1 h2 hf hf' hI' hP hx)
    · rw [hge, hg2] at hg1; cases hg1
    · rw [hge, hg2] at hg1; cases hg1
    · simpa [TState.adv, hM] using hA x

/-- **Inside a region a step keeps the agreement**: it writes no certified register. -/
theorem keeps_region {C : Cert} {env : Env Reg L} {s s1 s' : TState Reg} {g : Guard Reg} {i : Instr Reg}
    {r : StepOut L} (hw : (Instr.dsts i).all (fun x => C.M x == none) = true) (hF : StepFacts env s g i r s1)
    (hA : RAgree C s s') : RAgree C s1 s' := by
  intro x
  by_cases hx : x ∈ Instr.dsts i
  · have : C.M x = none := by simpa using List.all_eq_true.1 hw x hx
    rw [this]; trivial
  · rw [hF.regs x hx]; exact hA x

/-! ## Where a step goes -/

/-- `nextPc` is among the line's successors (`succs`) or the code's end. -/
theorem nextPc_mem {env : Env Reg L} {s : TState Reg} {g : Guard Reg} {i : Instr Reg} {q : Nat}
    (h : nextPc env s g i = some q) : q ∈ succs s.pc g i ∨ q = env.code.length := by
  unfold nextPc at h
  cases g with
  | none =>
    cases i <;> simp_all [Guard.eval, succs, Option.bind_eq_some_iff]
    obtain ⟨v, -, hv⟩ := h
    simp [List.mem_of_getElem? hv]
  | some pb =>
    cases hb : Guard.eval env s (some pb) with
    | none => simp [hb] at h
    | some b =>
      cases b <;> cases i <;> simp_all [succs, Option.bind_eq_some_iff]
      obtain ⟨v, -, hv⟩ := h
      simp [List.mem_of_getElem? hv]

/-- Off a branch, the next line is the following one or the code's end. -/
theorem nextPc_plain {env : Env Reg L} {s : TState Reg} {g : Guard Reg} {i : Instr Reg} {q : Nat}
    (hb : isBranch i = false) (h : nextPc env s g i = some q) :
    q = s.pc + 1 ∨ q = env.code.length := by
  unfold nextPc at h
  cases hg : g.eval env s with
  | none => simp [hg] at h
  | some b => cases b <;> cases i <;> simp_all [isBranch]

/-- Under a uniform guard and branch index, both lanes go to one line. -/
theorem nextPc_eq {C : Cert} {env env' : Env Reg L} (hm : Mates env env') {s s' : TState Reg} (hA : RAgree C s s')
    (hs : s.pc = s'.pc) {g : Guard Reg} {i : Instr Reg} (hg : C.guardU g = true) (hc : (choiceOf i).all C.U = true) :
    nextPc env s g i = nextPc env' s' g i := by
  have hv : ∀ idx ts, i = .brx idx ts → s.val env (.reg idx) = s'.val env' (.reg idx) := by
    rintro idx ts rfl
    have hu : C.M idx = some 0 := by simpa [choiceOf, Cert.U] using hc
    have := hA idx
    rw [hu] at this
    simpa [TState.val] using agree_zero.1 this
  unfold nextPc
  rw [guard_eq hA hg, hs, hm.code]
  cases hb : g.eval env' s' with
  | none => rfl
  | some b => cases b <;> cases i <;> simp_all

/-! ## The two runs -/

/-- Line `p` compares an operand across the warp (`ArgOk`, `checkedI`). -/
def Checked (code : List (Guard Reg × Instr Reg)) (p : Nat) : Bool :=
  match code[p]? with
  | some (_, i) => checkedI i
  | none => false

/-- A run's meetings. -/
def MeetIn : List (StepOut L) → L → Offer → Offers → Prop
  | [], _, _, _ => False
  | r :: rs, l, o, ins => MeetR r l o ins ∨ MeetIn rs l o ins

/-- **The invariant**: the lanes have made as many meetings, agree outside the certified bits, and are headed for one
line (`Cert.inRegion`). -/
def WSync (C : Cert) (n : Nat) (s s' : TState Reg) : Prop :=
  s.meets = s'.meets ∧ RAgree C s s' ∧ ∃ j, C.inRegion n j s.pc = true ∧ C.inRegion n j s'.pc = true

theorem Agree.symm {m a b : Option Nat} (h : Agree m a b) : Agree m b a := by
  cases m <;> cases a <;> cases b <;> simp only [Agree] at h ⊢
  exact fun i hi => (h i hi).symm

theorem WSync.symm {C : Cert} {n : Nat} {s s' : TState Reg} (h : WSync C n s s') : WSync C n s' s :=
  ⟨h.1.symm, fun r => (h.2.1 r).symm, h.2.2.elim fun j hj => ⟨j, hj.2, hj.1⟩⟩

theorem line_of_ok {C : Cert} {paramU blk : Bool} {code : List (Guard Reg × Instr Reg)} {sregs : List PTX.SReg}
    (hc : C.ok paramU blk code sregs = true) {p : Nat} {g : Guard Reg} {i : Instr Reg} (h : code[p]? = some (g, i)) :
    C.line paramU code.length p g i = true := by
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.2 ((g, i), p) (List.mk_mem_zipIdx_iff_getElem?.2 h)

/-- A record with a meeting after it is not its run's last, so where only the last may fail it does not. -/
theorem MeetIn.quiet {r : StepOut L} {rs : List (StepOut L)} {l : L} {o : Offer} {ins : Offers} (h : MeetIn rs l o ins)
    (q : ∀ x ∈ (r :: rs).dropLast, x.fails = false) : r.fails = false ∧ ∀ x ∈ rs.dropLast, x.fails = false := by
  cases rs with
  | nil => exact h.elim
  | cons => exact List.forall_mem_cons.1 q

/-- **A later meeting is at a later count**: every meeting of a run from `s` is at a count at least `s.meets`. -/
theorem meets_ge {env : Env Reg L} : ∀ {rs : List (StepOut L)} {s t : TState Reg}, Run env s rs t →
    ∀ {l : L} {o : Offer} {ins : Offers}, MeetIn rs l o ins → ∃ μ m, s.meets ≤ m ∧ l = env.meet μ m
  | [], _, _, _, _, _, _, h => h.elim
  | r :: rs, s, t, ⟨s1, hv, hr⟩, l, o, ins, h => by
    obtain ⟨g, i, -, hF⟩ := stepFacts hv
    rcases h with h | h
    · exact ⟨_, s.meets, le_rfl, (hF.meet l o ins h).2.2.1⟩
    · obtain ⟨μ, m, hm, rfl⟩ := meets_ge hr h
      have := hF.meets
      exact ⟨μ, m, by omega, rfl⟩

/-- A convergent line a lane headed for `j` stands at is `j`. -/
theorem pc_of_head {C : Cert} {n j q : Nat} (h : C.inRegion n j q = true) (hcv : C.cv q = true) (hq : q < n) :
    q = j := by
  simp only [Cert.inRegion, hcv, Bool.not_true, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  omega

/-- **A step inside a region**: no meeting, and the lane stays headed for its join in agreement. -/
theorem region_step {C : Cert} {paramU : Bool} {n p : Nat} {g : Guard Reg} {i : Instr Reg}
    (hl : C.line paramU n p g i = true) (hcv : C.cv p = false) (hpn : p < n) {env : Env Reg L}
    {s s1 s' : TState Reg} {r : StepOut L} (hp : s.pc = p) (hF : StepFacts env s g i r s1)
    (hcl : env.code.length = n) (hW : WSync C n s s') :
    (∀ l o ins, ¬MeetR r l o ins) ∧ (r.fails = false → WSync C n s1 s') := by
  simp only [Cert.line, hcv, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨hmask, hw⟩, hss⟩ := hl
  refine ⟨fun l o ins h => ?_, fun hf => ?_⟩
  · have := (hF.meet l o ins h).1
    simp_all
  obtain ⟨hmeets, hA, j, hj, hj'⟩ := hW
  have hJ : C.J p = j := by
    rw [hp] at hj
    unfold Cert.inRegion at hj
    by_cases hpj : p = j
    · subst hpj; simp [hcv] at hj; omega
    · simp [hcv, hpj] at hj; omega
  refine ⟨?_, keeps_region (by simpa using hw) hF hA, j, ?_, hj'⟩
  · have hn : i.mask = none := Option.isNone_iff_eq_none.1 (by simpa using hmask)
    rw [hF.meets]; simp [hn, hmeets]
  · rcases nextPc_mem (hF.pc hf) with h | h
    · rw [← hJ]; exact hss _ (hp ▸ h)
    · simp [Cert.inRegion, h, hcl]

/-- **A step at a convergent line, both lanes**: their meetings pair at one line with one checked operand, and they
stay in agreement, headed for one line, each a meeting on where the other met. -/
theorem conv_step {C : Cert} {paramU : Bool} {n p : Nat} {g : Guard Reg} {i : Instr Reg}
    (hl : C.line paramU n p g i = true) (hcv : C.cv p = true) {env env' : Env Reg L} (hm : Mates env env')
    (hcl : env.code.length = n) (hc : env.code[p]? = some (g, i)) {s s' s1 s1' : TState Reg} {r r' : StepOut L}
    (hp : s.pc = p) (hp' : s'.pc = p) (hmeets : s.meets = s'.meets) (hA : RAgree C s s')
    (hv : Valid env s r s1) (hv' : Valid env' s' r' s1') (hF : StepFacts env s g i r s1)
    (hF' : StepFacts env' s' g i r' s1')
    (hI : ∀ l o o' ins ins', MeetR r l o ins → MeetR r' l o' ins' → ins = ins') {PV : Nat → Nat → Nat → Nat}
    (hPV : ParamOk PV env s r) (hPV' : ParamOk PV env' s' r') :
    (∀ l l' o o' ins ins', MeetR r l o ins → MeetR r' l' o' ins' →
      l = l' ∧ o.site = o'.site ∧ (checkedI i = true →
        (∀ t n, i = .dealloc t n → (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg)) ∧
    (r.fails = false → r'.fails = false → WSync C n s1 s1') ∧
    (∀ l o ins, MeetR r l o ins → s1'.meets = s.meets + 1) ∧
    (∀ l o ins, MeetR r' l o ins → s1.meets = s.meets + 1) := by
  have hl0 := hl
  simp only [Cert.line, hcv, ite_true, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨hmk0, hw⟩, hbr⟩ := hl
  have hmk : ∀ m, i.mask = some m → C.guardU g = true ∧ C.srcU m = true ∧ C.argU i = true := by
    intro m hm'
    rw [hm'] at hmk0
    simpa [Bool.and_eq_true, and_assoc] using hmk0
  -- at a meeting line the guard is uniform
  have hgm : i.mask.isSome = true → g.eval env s = g.eval env' s' := by
    intro hs
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 hs
    exact guard_eq hA (hmk m hm').1
  refine ⟨fun l l' o o' ins ins' h h' => ?_, fun hf hf' => ?_, fun l o ins h => ?_, fun l o ins h => ?_⟩
  · obtain ⟨hs, -, hl, ho, ha, -⟩ := hF.meet l o ins h
    obtain ⟨hs', -, hl', ho', ha', -⟩ := hF'.meet l' o' ins' h'
    refine ⟨by rw [hl, hl', hm.meet, hmeets, maskAt_eq hm.window hA fun m hm' => (hmk m hm').2.1], by rw [ho, ho', hp, hp'], fun hk => ?_⟩
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 hs
    exact argOf_eq hm.window hA (hmk m hm').2.2 (ha hk) (ha' hk)
  · refine ⟨?_, keeps hl0 hcv hm hp hp' hmeets hA hc hv hv' hf hf' hI hPV hPV', ?_⟩
    · rw [hF.meets, hF'.meets, hmeets]
      by_cases hs : i.mask.isSome = true
      · rw [hgm hs]
      · simp [hs]
    · have h1 := hF.pc hf
      have h2 := hF'.pc hf'
      have hself : ∀ q, C.inRegion n (if C.cv q then q else C.J q) q = true := by
        intro q; by_cases hq : C.cv q <;> simp [Cert.inRegion, hq]
      have hpast : ∀ j q, n ≤ q → C.inRegion n j q = true := by
        intro j q hq; simp [Cert.inRegion, hq]
      have hcl' : env'.code.length = n := by rw [hm.code, hcl]
      by_cases hb : isBranch i = true
      · by_cases hu : (C.guardU g && (choiceOf i).all C.U) = true
        · have e := nextPc_eq hm hA (by rw [hp, hp']) (Bool.and_eq_true _ _ ▸ hu).1 (Bool.and_eq_true _ _ ▸ hu).2
          rw [h1, h2] at e
          rw [Option.some.inj e]
          exact ⟨_, hself _, hself _⟩
        · have hreg : ∀ q ∈ succs p g i, C.inRegion n (C.J p) q = true := by
            have := hl0
            simp only [Cert.line, hcv, ite_true, hb, hu, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false,
              Bool.and_eq_true, List.all_eq_true] at this
            exact this.2
          refine ⟨C.J p, ?_, ?_⟩
          · rcases nextPc_mem h1 with hq | hq
            · exact hreg _ (hp ▸ hq)
            · exact hpast _ _ (by omega)
          · rcases nextPc_mem h2 with hq | hq
            · exact hreg _ (hp' ▸ hq)
            · exact hpast _ _ (by omega)
      · have hb' : isBranch i = false := by simpa using hb
        rcases nextPc_plain hb' h1 with e1 | e1 <;> rcases nextPc_plain hb' h2 with e2 | e2
        · rw [hp] at e1; rw [hp'] at e2; rw [e1, e2]; exact ⟨_, hself _, hself _⟩
        · exact ⟨_, hself _, hpast _ _ (by omega)⟩
        · exact ⟨_, hpast _ _ (by omega), hself _⟩
        · exact ⟨0, hpast _ _ (by omega), hpast _ _ (by omega)⟩
  · obtain ⟨hs, hg, -⟩ := hF.meet l o ins h
    rw [hF'.meets, ← hgm hs, hg, ← hmeets]; simp [hs]
  · obtain ⟨hs, hg, -⟩ := hF'.meet l o ins h
    rw [hF.meets, hgm hs, hg]; simp [hs]

/-- **The two lanes' meetings agree**: from states in agreement (`WSync`), every meeting of one lane's run and every
meeting of the other's of the same count are at one word and offer one line, and one operand where the line is checked, provided the
meetings at one word read one instance, and no line of either run but its last fails. -/
theorem lanes {C : Cert} {paramU blk : Bool} {sregs : List PTX.SReg} {env env' : Env Reg L} (hm : Mates env env')
    (hc : C.ok paramU blk env.code sregs = true) {PV : Nat → Nat → Nat → Nat} :
    ∀ (N : Nat) (rs rs' : List (StepOut L)), rs.length + rs'.length ≤ N → ∀ {s s' t t' : TState Reg},
      WSync C env.code.length s s' → RunP env (ParamOk PV env) s rs t → RunP env' (ParamOk PV env') s' rs' t' →
      (∀ r ∈ rs.dropLast, r.fails = false) → (∀ r ∈ rs'.dropLast, r.fails = false) →
      (∀ l o o' ins ins', MeetIn rs l o ins → MeetIn rs' l o' ins' → ins = ins') →
      ∀ {μ μ' m o o' ins ins'}, MeetIn rs (env.meet μ m) o ins → MeetIn rs' (env.meet μ' m) o' ins' →
        env.meet μ m = env.meet μ' m ∧ o.site = o'.site ∧ (Checked env.code o.site = true →
          (∀ g t n, env.code[o.site]? = some (g, .dealloc t n) →
            (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg) := by
  intro N
  induction N with
  | zero =>
    intro rs rs' hN s s' t t' hW hr hr' hq hq' hI μ μ' m o o' ins ins' h h'
    cases rs with
    | nil => exact h.elim
    | cons => simp at hN
  | succ N ih =>
    intro rs rs' hN s s' t t' hW hr hr' hq hq' hI μ μ' m o o' ins ins' h h'
    cases rs with
    | nil => exact h.elim
    | cons r rest =>
    cases rs' with
    | nil => exact h'.elim
    | cons r' rest' =>
    have hr0 := hr
    have hr0' := hr'
    obtain ⟨s1, hv, hP1, hr⟩ := hr
    obtain ⟨s1', hv', hP1', hr'⟩ := hr'
    obtain ⟨g, i, hcode, hF⟩ := stepFacts hv
    obtain ⟨g', i', hcode', hF'⟩ := stepFacts hv'
    rw [hm.code] at hcode'
    have hn : s.pc < env.code.length := (List.getElem?_eq_some_iff.1 hcode).1
    have hn' : s'.pc < env.code.length := (List.getElem?_eq_some_iff.1 hcode').1
    have hl := line_of_ok hc hcode
    have hl' := line_of_ok hc hcode'
    have hlen : ∀ a b : List (StepOut L), a.length + b.length + 1 ≤ N + 1 → a.length + b.length ≤ N := fun _ _ h => by
      omega
    by_cases hcv : C.cv s.pc = true
    swap
    · -- lane 1 inside a region steps alone
      obtain ⟨hno, hW1⟩ := region_step hl (by simpa using hcv) hn rfl hF rfl hW
      rcases h with h | h
      · exact absurd h (hno _ _ _)
      · exact ih rest (r' :: rest') (hlen _ _ (by simp at hN ⊢; omega)) (hW1 (h.quiet hq).1) hr hr0' (h.quiet hq).2 hq'
          (fun l o o' ins ins' h h' => hI l o o' ins ins' (.inr h) h') h h'
    by_cases hcv' : C.cv s'.pc = true
    swap
    · -- lane 2 inside a region steps alone
      obtain ⟨hno, hW1⟩ := region_step hl' (by simpa using hcv') hn' rfl hF' (by rw [hm.code]) hW.symm
      rcases h' with h' | h'
      · exact absurd h' (hno _ _ _)
      · exact ih (r :: rest) rest' (hlen _ _ (by simp at hN ⊢; omega)) (hW1 (h'.quiet hq').1).symm hr0 hr'
          hq (h'.quiet hq').2
          (fun l o o' ins ins' h h' => hI l o o' ins ins' h (.inr h')) h h'
    -- both at convergent lines: both at `j`, one line
    obtain ⟨hmeets, hA, j, hj, hj'⟩ := hW
    have hpp : s'.pc = s.pc := by rw [pc_of_head hj hcv hn, pc_of_head hj' hcv' hn']
    rw [hpp, hcode] at hcode'
    obtain ⟨rfl, rfl⟩ : g' = g ∧ i' = i := by simp only [Option.some.injEq, Prod.mk.injEq] at hcode'; exact ⟨hcode'.1.symm, hcode'.2.symm⟩
    obtain ⟨hpair, hW1, hx1, hx2⟩ := conv_step hl hcv hm rfl hcode rfl hpp hmeets hA hv hv' hF hF'
      (fun l o o' ins ins' h h' => hI l o o' ins ins' (.inl h) (.inl h')) hP1 hP1'
    rcases h with h | h <;> rcases h' with h' | h'
    · obtain ⟨hl, hs, ha⟩ := hpair _ _ _ _ _ _ h h'
      refine ⟨hl, hs, fun hk hd => ha ?_ ?_⟩
      · rw [(hF.meet _ _ _ h).2.2.2.1] at hk
        simpa [Checked, hcode] using hk
      · exact fun t n he => hd g' t n (by rw [(hF.meet _ _ _ h).2.2.2.1, hcode, he])
    · exfalso
      obtain ⟨_, n, hm1, hlm⟩ := meets_ge hr'.run h'
      rw [hx1 _ _ _ h] at hm1
      rw [hm.meet] at hlm
      have := hm.inj hlm
      have := hm.inj (hF.meet _ _ _ h).2.2.1
      omega
    · exfalso
      obtain ⟨_, n, hm1, hlm⟩ := meets_ge hr.run h
      rw [hx2 _ _ _ h'] at hm1
      have := hm.inj hlm
      have := hm.inj ((hF'.meet _ _ _ h').2.2.1.trans (by rw [hm.meet]))
      omega
    · exact ih rest rest' (hlen _ _ (by simp at hN ⊢; omega)) (hW1 (h.quiet hq).1 (h'.quiet hq').1)
        hr hr' (h.quiet hq).2 (h'.quiet hq').2
        (fun l o o' ins ins' h h' => hI l o o' ins ins' (.inr h) (.inr h')) h h'

end Lachesis.Warp
