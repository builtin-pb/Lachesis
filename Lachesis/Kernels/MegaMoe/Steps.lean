import Kernels.MegaMoe.Follow
import Proofs.Kit.Warp.LaneStep

/-! # What a step does, line by line -/

namespace Lachesis.MegaMoe
open Front Flow Warp

variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} {p x : Nat}

/-- What a meeting's step leaves, under mask `μ`. -/
theorem meet_any {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) :
    ∃ μ, μ = i.maskAt e s ∧ (if (if (MeetOk s told.ins && ok) = true then so else none).isSome = true then (if (MeetOk s told.ins && ok) = true then (⟨syncEvs e s μ x ord told ++ rest, []⟩ : Rec) else ⟨[[meetEv e s μ x told.ins]], []⟩) else StepOut.fail (if (MeetOk s told.ins && ok) = true then ⟨syncEvs e s μ x ord told ++ rest, []⟩ else ⟨[[meetEv e s μ x told.ins]], []⟩)) = r ∧
      { (if (MeetOk s told.ins && ok) = true then so else none).elim (s.past e i pick) TState.adv with meets := s.meets + 1 } = s' :=
  ⟨_, rfl, (meetStep_read h).2⟩
theorem meet_full {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (hμ : i.maskAt e s = full) (h : meetStep e s i x ord told pick rest so ok = some (r, s')) :
    (if (if (MeetOk s told.ins && ok) = true then so else none).isSome = true then (if (MeetOk s told.ins && ok) = true then (⟨syncEvs e s full x ord told ++ rest, []⟩ : Rec) else ⟨[[meetEv e s full x told.ins]], []⟩) else StepOut.fail (if (MeetOk s told.ins && ok) = true then ⟨syncEvs e s full x ord told ++ rest, []⟩ else ⟨[[meetEv e s full x told.ins]], []⟩)) = r ∧
      { (if (MeetOk s told.ins && ok) = true then so else none).elim (s.past e i pick) TState.adv with meets := s.meets + 1 } = s' := by
  obtain ⟨_, rfl, h⟩ := meet_any h; rwa [hμ] at h
/-- The warp's barrier is a meeting of the whole warp. -/
theorem barWarp_step {m : Src Nat} {told : Told} {pick : Pick} (h : Instr.step e s told pick (.barWarp m) = some (r, s')) : meetStep e s (.barWarp m) 0 true told pick [] (some s) = some (r, s') := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h; exact h
/-- An election is a meeting too, and gives the lane that the launch elects. -/
theorem elect_step {x p : Nat} {m : Src Nat} {told : Told} {pick : Pick} (hμ : (Instr.elect x p m : Instr Nat).maskAt e s = full) (h : Instr.step e s told pick (.elect x p m) = some (r, s')) :
    ∃ l, e.elected full = some l ∧ meetStep e s (.elect x p m) 0 false told pick [] (some ((s.set x l).set p (if l = e.lane then 1 else 0))) = some (r, s') := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, l, hl, h⟩ := h
  have : v % 2 ^ 32 = full := by rw [← hμ]; simp [Instr.maskAt, Instr.mask, hv]
  rw [this] at hl
  exact ⟨l, hl, h⟩
theorem mask_lits : ((List.range len).all fun p => match (line p).2.mask with | none => true | some m => match rd (bankAt p) m with | some t => sameT (strip t) (.lit full) | none => false) = true := by decide +kernel

/-- One step of a thread on its tape. -/
structure Nx (e : Env Nat Loc) (ρ : Valuation) (s : State) (r : Rec) (s' : State) : Prop where
  code : e.code = (List.range len).map line
  win : ρ 4 = e.window
  lt32 : e.window < 2 ^ 32
  inv : Inv ρ s
  next : Next e s r s'

theorem Tape.nx {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Tape e rs z st ρ) (hcode : e.code = (List.range len).map line) (hs : e.window < 2 ^ 32) {i : Nat} (hi : rs[i]? = some r) : Nx e (ρ i) (st i) r (st (i + 1)) := by
  obtain ⟨h1, h2, -⟩ := T.inv (List.getElem?_eq_some_iff.1 hi).1.le
  exact ⟨hcode, h2, hs, h1, T.step hi⟩

namespace Nx
variable (N : Nx e ρ s r s')
include N

theorem lt : s.pc < len := (inv_step N.code N.win N.lt32 N.inv N.next).2.1
theorem on : OnBlock s.pc ∧ Has ρ (bankAt s.pc) s := N.inv.resolve_left (by have := N.lt; omega)
theorem fetch : e.code[s.pc]? = some (line s.pc) := by rw [N.code]; simp [N.lt]
theorem out : Has (bump s.pc s' ρ) (evolve s.pc (bankAt s.pc)) s' := (line_step N.win N.lt32 rfl N.fetch N.on.2 N.on.1.fine.clear N.on.1.fine.ok N.next).1
theorem hlen : e.code.length = len := by rw [N.code]; simp

theorem parts {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) : (Guard.srcs g ++ i.srcs).all (fun a => (rd (bankAt s.pc) a).isSome) = true ∧ formed (bankAt s.pc) i = true ∧ (Instr.dsts i).length ≤ 8 := by
  have h := N.on.1.fine.ok
  unfold lineOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem reads {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) : ∀ a ∈ Guard.srcs g ++ i.srcs, ∃ t, rd (bankAt s.pc) a = some t ∧ s.val e a = some (t.eval ρ) := by
  intro a ha
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (N.parts hl).1 a ha)
  exact ⟨t, ht, rd_ok N.win N.lt32 N.on.2 ht⟩

/-- A line that fails records nothing else, and gives what it writes any numbers. -/
theorem fails {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (h : Fails e s r s') : r = ⟨[[.fail]], []⟩ ∧ s' = { s with pc := if i.holds then len else s.pc + 1, regs := s'.regs } ∧ ∀ d, if d ∈ i.dsts then (s'.regs d).isSome else s'.regs d = s.regs d := by
  have := h.of_set (line := by rw [N.fetch, hl]) fun a ha => by obtain ⟨t, -, h⟩ := N.reads hl a ha; rw [h]; rfl
  rwa [N.hlen] at this

/-- A step or a failure: which, for a line whose guard holds. -/
theorem took {i : Instr Nat} (hl : line s.pc = (none, i)) (hf : r.fails = false) : Took e s i r s' := by
  rcases N.next with h | h
  · exact Flow.took (by rw [N.fetch, hl]) rfl h
  · rw [h.fail] at hf; cases hf

theorem meets0 (hm : (line s.pc).2.mask = none) : s'.meets = s.meets := by
  generalize hl : line s.pc = l at hm; obtain ⟨g, i⟩ := l
  rcases N.next with h | h
  · obtain ⟨g', i', hc, F⟩ := stepFacts h
    rw [N.fetch, hl] at hc; cases hc
    have := F.meets; simp only at hm; simpa [hm] using this
  · rw [(N.fails hl h).2.1]

theorem meets1 {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) (hf : r.fails = false) : s'.meets = s.meets + 1 := by
  rcases N.next with h | h
  · obtain ⟨g', i', hc, F⟩ := stepFacts h
    rw [N.fetch, hl] at hc; cases hc
    have := F.meets; simpa [hm, Guard.eval] using this
  · rw [h.fail] at hf; cases hf

/-- **Every meeting of the text is the whole warp's**: the mask is the full one, given at once or held in a register. -/
theorem mask_full {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hs : i.mask.isSome) : ∃ m v, i.mask = some m ∧ s.val e m = some v ∧ v % 2 ^ 32 = full := by
  have h := List.all_eq_true.1 mask_lits s.pc (List.mem_range.2 N.lt)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
  rw [hl] at h
  simp only [hm] at h
  split at h
  · rename_i t ht
    refine ⟨m, _, hm, rd_ok N.win N.lt32 N.on.2 ht, ?_⟩
    rw [← strip_eval, sameT_eq h]; exact (by decide : full % 2 ^ 32 = full)
  · cases h
theorem mask_at {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) : i.maskAt e s = full := by
  unfold Instr.maskAt
  cases hm : i.mask with
  | none => rfl
  | some m =>
    obtain ⟨m', v, h0, h1, h2⟩ := N.mask_full hl (by rw [hm]; rfl)
    obtain rfl := Option.some.inj (hm.symm.trans h0)
    rw [Option.bind_some, h1]; exact h2

end Nx
/-- The mask is full: known, or of a line of the text. -/
macro "fullmask" : tactic => `(tactic| first | assumption | exact Nx.mask_at (by assumption) (by assumption) | exact Nx.mask_at (by assumption) rfl)
namespace Nx
variable (N : Nx e ρ s r s')
include N

/-- Off a branch, a line goes on to the next. -/
theorem straight {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hp : plain i = true) (hf : i.holds = false ∨ r.fails = false) : s'.pc = s.pc + 1 := by
  have hfm := (N.parts hl).2.1
  rcases N.next with h | h
  · obtain ⟨g', i', hc, F⟩ := stepFacts h
    rw [N.fetch, hl] at hc; cases hc
    unfold Valid at h; rw [N.fetch, hl] at h
    obtain ⟨told, pick, hst⟩ := h
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨b, hb, hst⟩ := hst
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst; rw [← hst.2]; rfl
    | true =>
      simp only [↓reduceIte] at hst
      by_cases ha : ∃ k a xs mb, i = .stAsync k a xs mb
      · obtain ⟨k, a, xs, mb, rfl⟩ := ha
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        casesm* _ ∧ _, ∃ _, _; subst_vars; rfl
      · have hw : Sym.writes i = some (Instr.dsts i) := by
          cases i <;> simp only [plain, formed, Bool.false_eq_true] at hp hfm <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ ha
        rcases Sym.step_frame hw hst with ⟨h1, -⟩ | ⟨h0, h1, -⟩
        · exact h1
        · rcases hf with hf | hf
          · rw [h0] at hf; cases hf
          · have h2 := F.pc hf
            unfold nextPc at h2; rw [hb] at h2
            cases i <;> simp [Instr.holds] at h0
            · simpa using h2.symm
            · cases hp
  · have h1 := (N.fails hl h).2.1
    rcases hf with hf | hf
    · rw [h1, hf]; rfl
    · rw [h.fail] at hf; cases hf

theorem ended (hl : line s.pc = (none, .exit) ∨ line s.pc = (none, .trap)) : s'.pc = len := by
  rcases hl with hl | hl
  · rcases N.next with h | h
    · obtain ⟨_, _, h⟩ := Flow.took (by rw [N.fetch, hl]) rfl h
      cases h; exact N.hlen
    · exfalso; exact h.noStep.2 _ _ (by unfold Valid; rw [N.fetch, hl]; exact ⟨.all, .all, rfl⟩)
  · rcases N.next with h | h
    · obtain ⟨_, _, h⟩ := Flow.took (by rw [N.fetch, hl]) rfl h
      cases h
    · rw [(N.fails hl h).2.1]; rfl

/-- A branch that is always taken. -/
theorem goes {q : Nat} (hl : line s.pc = (none, .bra q)) : s'.pc = q ∧ s'.regs = s.regs := by
  rcases N.next with h | h
  · obtain ⟨_, _, h⟩ := Flow.took (by rw [N.fetch, hl]) rfl h
    cases h; exact ⟨rfl, rfl⟩
  · exfalso; exact h.noStep.2 _ _ (by unfold Valid; rw [N.fetch, hl]; exact ⟨.all, .all, rfl⟩)

/-- A branch on a register. -/
theorem branch {q c : Nat} (hl : line s.pc = (some (c, true), .bra q)) : ∃ v, s.regs c = some v ∧ s'.pc = (if v ≠ 0 then q else s.pc + 1) ∧ s'.regs = s.regs := by
  obtain ⟨t, -, hv⟩ := N.reads hl (.reg c) (by simp [Guard.srcs])
  refine ⟨_, hv, ?_⟩
  change s.regs c = _ at hv
  have hs : ∀ r z, Valid e s r z → z.pc = (if t.eval ρ ≠ 0 then q else s.pc + 1) ∧ z.regs = s.regs := fun r z h => by
    unfold Valid at h; rw [N.fetch, hl] at h
    obtain ⟨_, _, h⟩ := h
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    by_cases h0 : t.eval ρ = 0
    · simp only [h0, bne_self_eq_false, beq_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp [h0, TState.adv]
    · simp only [bne_iff_ne.2 h0, beq_true, ↓reduceIte, Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp [h0]
  rcases N.next with h | h
  · exact hs _ _ h
  · exfalso
    refine h.noStep.2 ⟨[], []⟩ (if t.eval ρ = 0 then s.adv else { s with pc := q }) ?_
    unfold Valid; rw [N.fetch, hl]
    refine ⟨.all, .all, ?_⟩
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    by_cases h0 : t.eval ρ = 0 <;> simp [h0, Instr.step]

/-- What arithmetic leaves, where the model has one result. -/
theorem alu {o : AluOp} {d : Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .alu o d xs)) (ho : detOp o = true) : ∃ ts, xs.mapM (rd (bankAt s.pc)) = some ts ∧ s'.regs d = some (o.apply (ts.map (Term.eval ρ))) := by
  obtain ⟨ts, hts⟩ := reads_ts (b := bankAt s.pc) (as := xs) fun a ha => by obtain ⟨t, h, -⟩ := N.reads hl a (List.mem_append_right _ (by simpa [Instr.srcs] using ha)); rw [h]; rfl
  refine ⟨ts, hts, ?_⟩
  have hv := rds_ok N.win N.lt32 N.on.2 hts
  have hf := (N.parts hl).2.1
  simp only [formed, Bool.and_eq_true, beq_dec, decide_eq_true_eq] at hf
  rcases N.next with h | h
  · obtain ⟨_, _, h⟩ := Flow.took (by rw [N.fetch, hl]) rfl h
    simp only [Instr.step, hv, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, ⟨-, hg⟩, -, rfl⟩ := h
    simp only [AluOp.gives, detOp_unspec ho, beq_iff_eq] at hg
    simp [TState.adv, TState.set, hg]
  · exfalso
    refine h.noStep.2 ⟨[], []⟩ (s.set d (o.apply (ts.map (Term.eval ρ)))).adv ?_
    unfold Valid; rw [N.fetch, hl]
    exact ⟨.all, .all (o.apply (ts.map (Term.eval ρ))), by simp [step, Guard.eval, Instr.step, hv, hf.2, guard, AluOp.gives, detOp_unspec ho]⟩
end Nx
end Lachesis.MegaMoe
