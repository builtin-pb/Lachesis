import Kernels.SparseAttention.PrologueDefs
import Kernels.SparseAttention.Arithmetic
import Proofs.Kit.Warp.Later
import Proofs.Kit.Walk
import Proofs.Kit.Sym

/-! # Control flow past a failed line

As in FA4Causal.KeepStep, the bounds here apply to Next, including
both kinds of failure. Guards matter only at a change of role. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

/-- The additional gather shuffle has to be settled at its warp
meeting, like the two shuffles in the prologue. -/
def Step (e : Env Reg Loc) (t : Thread k) (s : State) (r : Rec) (z : State) : Prop :=
  Next e s r z ∧ (s.pc = 2152 → z.regs 2494 = some (wp t))

/-- The text's instructions, and its guards. -/
def mine : Instr Reg → Bool
  | .alu .. | .approx .. | .unpack .. | .bra .. | .mma .. | .elect .. | .waitLoop .. | .st .. | .ld .. | .fence .. | .tcLd .. | .arrive .. | .mbInit .. | .tcSt .. | .clcQuery .. | .shfl .. | .bar .. | .policy .. | .cpBulk .. | .tcWait .. | .commit ..
  | .trap | .tcCp .. | .ldNc .. | .mbTx .. | .cpAsync .. | .cpArrive .. | .mapa .. | .prefetchMap .. | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit | .tryCancel .. | .alloc .. | .relinquish | .dealloc .. => true
  | _ => false
def lineMine (_p : Nat) (l : Flow.Line) : Bool := mine l.2 && match l with
  | (some (_, b), .bra _) => b
  | (some _, .exit) => false
  | (some (_, b), _) => b
  | _ => true
noncomputable def thousandMine (a : Nat) : Bool := (List.range 1000).all fun i => match line (a + i) with | (g, i') => !Nat.blt (a + i) 3212 || lineMine (a + i) (g, i')
theorem my0 : thousandMine 0 = true := by decide +kernel
theorem my1 : thousandMine 1000 = true := by decide +kernel
theorem my2 : thousandMine 2000 = true := by decide +kernel
theorem my3 : thousandMine 3000 = true := by decide +kernel
theorem lines_mine {p : Nat} (hp : p < 3212) : lineMine p (line p) = true := by
  have key : ∀ a, thousandMine a = true → a ≤ p → p < a + 1000 → lineMine p (line p) = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega] at this
    have h3 : Nat.blt p 3212 = true := Nat.ble_eq_true_of_le hp
    simpa only [h3, Bool.not_true, Bool.false_or] using this
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ 3000 ≤ p by omega with h | h | h | h
  exacts [key 0 my0 (by omega) (by omega), key _ my1 h.1 (by omega),
    key _ my2 h.1 (by omega), key _ my3 h (by omega)]

/-! ## Where a step leads -/

theorem line_at (h : Setup k d) {g : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[s.pc]? = some (g, i)) : s.pc < 3212 ∧ line s.pc = (g, i) := by
  have hp : s.pc < 3212 := by
    have := (List.getElem?_eq_some_iff.1 hc).1
    rwa [h.length t] at this
  exact ⟨hp, Option.some.inj ((h.code t (i := s.pc) (Nat.ble_eq_true_of_le hp)).symm.trans hc)⟩

/-- A line whose step says that it failed leaves the thread at the next line, or, at a barrier, at the end. -/
theorem fails_pc {ev : Env Reg Loc} {i : Instr Reg} (hi : mine i = true) (hq : i.quiet = false) {told : Told} {pick : Pick} (h : Instr.step ev s told pick i = some (r, z)) : z.pc = s.pc + 1 ∨ z.pc = ev.code.length := by
  have meet {j : Instr Reg} {x : Nat} {ord ok : Bool} {rest : List (List (Ev Loc))} {s' : Option State} {r : Rec} (h : meetStep ev s j x ord told pick rest s' ok = some (r, z)) (h' : ∀ s1, s' = some s1 → s1.pc = s.pc) : z.pc = s.pc + 1 ∨ z.pc = ev.code.length := by
    rcases Sym.meetStep_frame h with ⟨s1, h1, rfl⟩ | rfl
    · exact .inl (by simp [TState.adv, h' s1 h1])
    · simp only [TState.past]; split <;> simp
  have tc {j : Instr Reg} {x : Nat} {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))} (h : tcStep ev s j x told pick rest after = some (r, z)) : z.pc = s.pc + 1 ∨ z.pc = ev.code.length := by
    unfold tcStep at h
    split at h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;> exact meet h fun _ e => by cases e; rfl
  cases i
  case cpBulk => exact .inl (by rw [(cpBulk_own h).2]; rfl)
  case tcLd =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, ⟨_, _⟩, h, -, rfl⟩ := h
    exact meet h fun _ e => by cases e; simp
  case tcSt =>
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, ⟨_, _⟩, h, -, rfl⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case alloc | dealloc | relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    repeat obtain ⟨_, -, h⟩ := h
    exact tc h
  case bar f =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    split at h <;> simp only [Option.bind_eq_some_iff] at h
    · obtain ⟨_, -, _, e, h⟩ := h; cases e
      exact meet h fun _ e => by cases e; rfl
    · obtain ⟨_, e, h⟩ := h; cases e
      exact meet h fun _ e => by cases e; rfl
  case shfl =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    split at h <;> exact meet h fun _ e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case vote | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case barWarp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case tcWait => exact meet h fun _ e => by cases e; rfl
  all_goals first | (cases hi; done) | cases hq

/-- From a state at line `p` to one after it: by falling to the next line, by a jump, or to the end. -/
def Goes (regs : Nat → Option Nat) (p p' : Nat) : Prop := p' = 3212 ∨ (p' = p + 1 ∧ (line p).2 ≠ .exit ∧ ∀ j g, line p = (g, .bra j) → ∃ x b, g = some (x, b) ∧ ∀ y, regs x = some y → y = 0) ∨
  ∃ j g, line p = (g, .bra j) ∧ p' = j ∧ ∀ x b, g = some (x, b) → ∀ y, regs x = some y → y ≠ 0

theorem guard_true {p x : Nat} {b : Bool} {i : Instr Reg} (h : lineMine p (some (x, b), i) = true) : b = true := by
  unfold lineMine at h
  rw [Bool.and_eq_true] at h
  have h := h.2
  cases i <;> first | exact h | cases h

theorem valid_goes (h : Setup k d) (hv : Valid (env k d t) s r z) : s.pc < 3212 ∧ (∀ x ∉ Instr.dsts (line s.pc).2, z.regs x = s.regs x) ∧ Goes s.regs s.pc z.pc := by
  obtain ⟨g, i, hc, F⟩ := Warp.stepFacts hv
  obtain ⟨hp, hl⟩ := line_at h hc
  have hm := lines_mine hp
  refine ⟨hp, by rw [hl]; exact F.regs, ?_⟩
  rw [hl] at hm
  have hm0 := hm
  simp only [lineMine, Bool.and_eq_true] at hm
  unfold Valid at hv; rw [hc] at hv
  rcases post_of_step hv with ⟨hg, told, pick, hs⟩ | ⟨hg, rfl, rfl⟩
  · have gd : ∀ x b, g = some (x, b) → ∀ y, s.regs x = some y → y ≠ 0 := by
      rintro x b rfl y hy
      have hb : b = true := guard_true hm0
      subst hb
      simpa [Guard.eval, TState.val, hy] using hg
    by_cases hb : ∃ j, i = .bra j
    · obtain ⟨j, rfl⟩ := hb
      cases hs
      exact .inr (.inr ⟨j, g, hl, rfl, gd⟩)
    by_cases he : i = .exit
    · subst he; cases hs; exact .inl (h.length t)
    have next : z.pc = s.pc + 1 ∨ z.pc = (env k d t).code.length := by
      cases hq : i.quiet with
      | false => exact fails_pc hm.1 hq hs
      | true =>
        have := F.pc (by
          have hv' : Valid (env k d t) s r z := by unfold Valid; rw [hc]; exact hv
          exact hv'.quiet hc hq)
        unfold Warp.nextPc at this
        rw [hg] at this
        cases i <;> first | (cases hm.1; done) | (exact (hb ⟨_, rfl⟩).elim) | (exact (he rfl).elim) | (exact .inl (Option.some.inj this).symm) | cases this
    rcases next with e | e
    · exact .inr (.inl ⟨e, by rw [hl]; exact he, fun j g' e' => (hb ⟨j, by rw [hl] at e'; exact congrArg Prod.snd e'⟩).elim⟩)
    · exact .inl (e.trans (h.length t))
  · refine .inr (.inl ⟨rfl, ?_, fun j g' e' => ?_⟩)
    · rw [hl]; rintro he; dsimp only at he
      subst he
      cases g with
      | none => cases hg
      | some g => simp at hm
    · rw [hl] at e'; cases e'
      cases g with
      | none => cases hg
      | some g =>
        obtain ⟨x, b⟩ := g
        have hb : b = true := guard_true hm0
        subst hb
        exact ⟨x, true, rfl, fun y hy => by simpa [Guard.eval, TState.val, hy] using hg⟩

theorem next_goes (h : Setup k d) (hn : Next (env k d t) s r z) : s.pc < 3212 ∧ (∀ x ∉ Instr.dsts (line s.pc).2, z.regs x = s.regs x) ∧ Goes s.regs s.pc z.pc := by
  rcases hn with hv | hf
  · exact valid_goes h hv
  have no := hf.noStep
  cases hf with
  | @error g i left hc _ =>
    obtain ⟨hp, hl⟩ := line_at h hc
    refine ⟨hp, fun x hx => by rw [hl] at hx; simp only [TState.past]; exact ite_eq_right hx, ?_⟩
    simp only [TState.past]
    split
    · exact .inl (h.length t)
    have can {b : Bool} (hg : g.eval (env k d t) s = some b) (hs : ∃ j, i = .bra j ∨ i = .exit) : False := by
      cases b with
      | false => exact (no.2 _ _ (skip hc hg).1)
      | true =>
        obtain ⟨j, rfl | rfl⟩ := hs
        · obtain ⟨_, _, hv⟩ := (show Can (env k d t) s (.bra j) from ⟨.all, .all, _, _, rfl⟩).valid hc hg; exact no.2 _ _ hv
        · obtain ⟨_, _, hv⟩ := (show Can (env k d t) s .exit from ⟨.all, .all, _, _, rfl⟩).valid hc hg; exact no.2 _ _ hv
    refine .inr (.inl ⟨rfl, ?_, fun j g' e' => ?_⟩)
    · rw [hl]; rintro he; dsimp only at he; subst he
      have hm := lines_mine hp
      rw [hl] at hm
      cases g with
      | none => exact can (b := true) rfl ⟨0, .inr rfl⟩
      | some g => simp [lineMine] at hm
    · rw [hl] at e'; cases e'
      cases g with
      | none => exact (can (b := true) rfl ⟨j, .inl rfl⟩).elim
      | some g => exact ⟨g.1, g.2, rfl, fun y hy => (can (b := (y != 0) == g.2) (by simp [Guard.eval, TState.val, hy]) ⟨j, .inl rfl⟩).elim⟩
  | @unset g i r b full regs hc _ fill does left =>
    obtain ⟨hp, hl⟩ := line_at h hc
    obtain ⟨-, -, g1⟩ := valid_goes h does
    refine ⟨hp, by rw [hl]; exact left, ?_⟩
    rcases g1 with e | ⟨e, e1, e2⟩ | ⟨j, g', e1, e2, e3⟩
    · exact .inl e
    · exact .inr (.inl ⟨e, e1, fun j g' e' => let ⟨x, b, h1, h2⟩ := e2 j g' e'; ⟨x, b, h1, fun y hy => h2 y (fill _ _ hy)⟩⟩)
    · exact .inr (.inr ⟨j, g', e1, e2, fun x b hx y hy => e3 x b hx y (fill _ _ hy)⟩)

/-- An arithmetic line on numbers that are known, and whose result the model does not leave open. -/
theorem next_alu (hn : Next (env k d t) s r z) {o : AluOp} {a : Nat} {as : List (Src Reg)} {ns : List Nat} (hc : (env k d t).code[s.pc]? = some (none, .alu o a as)) (hs : as.mapM (s.val (env k d t)) = some ns) (ha : as.length = o.arity) (hu : o.unspec ns = none) :
    r = ⟨[], []⟩ ∧ z = (s.set a (o.apply ns)).adv := by
  have can : Can (env k d t) s (.alu o a as) := ⟨.all, .all (o.apply ns), ⟨[], []⟩, _, by simp [Instr.step, hs, ha, guard, (gives_apply hu).2 rfl]; rfl⟩
  rcases hn with hv | hf
  · obtain ⟨_, _, hr⟩ := took hc rfl hv
    simp only [Instr.step, hs, ha, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, hg, rfl, rfl⟩ := hr
    rw [(gives_apply hu).1 hg]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, hv⟩ := can.valid hc rfl
    exact (hf.noStep.2 _ _ hv).elim

end Lachesis.SparseAttention.Shield
