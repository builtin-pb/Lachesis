import Kernels.FA4Causal.KeepMine
import Proofs.Kit.Warp.Later
import Proofs.Kit.Walk
import Proofs.Kit.Sym

/-! # What the table says of a thread goes on, whatever one line is told and whether or not it fails -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec} {n pt : Nat}

/-! ## Where a step leads -/

theorem line_at (h : Setup k d q) {g : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[s.pc]? = some (g, i)) : s.pc < 5840 ∧ line s.pc = (g, i) := by
  have hp : s.pc < 5840 := by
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
  all_goals first | (cases hi; done) | (cases hq; done)

/-- From a state at line `p` to one after it: by falling to the next line, by a jump, or to the end. -/
def Goes (regs : Nat → Option Nat) (p p' : Nat) : Prop := p' = 5840 ∨ (p' = p + 1 ∧ (line p).2 ≠ .exit ∧ ∀ j g, line p = (g, .bra j) → ∃ x b, g = some (x, b) ∧ ∀ y, regs x = some y → y = 0) ∨
  ∃ j g, line p = (g, .bra j) ∧ p' = j ∧ ∀ x b, g = some (x, b) → ∀ y, regs x = some y → y ≠ 0

theorem guard_true {p x : Nat} {b : Bool} {i : Instr Reg} (h : lineMine p (some (x, b), i) = true) : b = true := by
  unfold lineMine at h
  rw [Bool.and_eq_true] at h
  have h := h.2
  cases i <;> first | exact h | cases h | exact (Bool.and_eq_true_iff.1 h).1

theorem valid_goes (h : Setup k d q) (hv : Valid (env k d t) s r z) : s.pc < 5840 ∧ (∀ x ∉ Instr.dsts (line s.pc).2, z.regs x = s.regs x) ∧ Goes s.regs s.pc z.pc := by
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
        cases i <;> first | (cases hm.1; done) | (exact (hb ⟨_, rfl⟩).elim) | (exact (he rfl).elim) | (exact .inl (Option.some.inj this).symm)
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

theorem next_goes (h : Setup k d q) (hn : Next (env k d t) s r z) : s.pc < 5840 ∧ (∀ x ∉ Instr.dsts (line s.pc).2, z.regs x = s.regs x) ∧ Goes s.regs s.pc z.pc := by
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

/-! ## What the table says of the registers -/

/-- The rows that live at line `p` hold. -/
def Known (p x v : Nat) (regs : Nat → Option Nat) : Prop := ∀ e ∈ tab, e.live p = true → regs e.r = some (e.v.at x v)

section
variable {p x v x' v' : Nat} {ok : Row → Bool}
theorem row_known (hk : Known p x v s.regs) (hok : ∀ e, ok e = true → e.v.at x' v' = e.v.at x v) {a y : Nat} (hr : row_ ok p x' v' a = some y) : s.regs a = some y := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hr
  have h1 := List.find?_some he
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  obtain rfl := Nat.eq_of_beq_eq_true h1
  rw [hk e (List.mem_of_find?_eq_some he) h2, hok e h3]
theorem rowS_known (h : Setup k d q) (hk : Known p x v s.regs) (hok : ∀ e, ok e = true → e.v.at x' v' = e.v.at x v) {a : Src Nat} {y : Nat} (hr : rowS ok p x' v' a = some y) : s.val (env k d t) a = some y := by
  cases a with
  | reg a => exact row_known hk hok hr
  | imm => exact hr
  | shared => change some ((env k d t).window + _) = _; rw [h.window t, Nat.zero_add]; exact hr
  | disp a w j =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp [TState.val, row_known hk hok hu]
theorem rowL_known (h : Setup k d q) (hk : Known p x v s.regs) (hok : ∀ e, ok e = true → e.v.at x' v' = e.v.at x v) : ∀ {as : List (Src Nat)} {ys : List Nat}, rowL ok p x' v' as = some ys → as.mapM (s.val (env k d t)) = some ys
  | [], _, hr => by cases hr; rfl
  | a :: as, ys, hr => by
    unfold rowL at hr
    split at hr
    · rename_i h1 h2
      cases hr
      simp [List.mapM_cons, rowS_known h hk hok h1, rowL_known h hk hok h2]
    · cases hr
end
theorem ok_fixed (x v : Nat) (e : Row) (h : e.fixed = true) : e.v.at 0 0 = e.v.at x v := by
  unfold Row.fixed at h; split at h
  · rename_i h1; rw [h1]; rfl
  · cases h
theorem ok_tid (x v : Nat) (e : Row) (h : e.byTid = true) : e.v.at x 0 = e.v.at x v := by
  unfold Row.byTid at h; split at h
  · rename_i h1; rw [h1]; rfl
  · rename_i h1; rw [h1]; rfl
  · cases h
theorem ok_stage (x v : Nat) (e : Row) (h : e.byStage = true) : e.v.at 0 v = e.v.at x v := by
  unfold Row.byStage at h; split at h
  · cases h
  · cases h1 : e.v <;> simp_all [Holds.at]

/-- An arithmetic line on numbers that are known, and whose result the model does not leave open. -/
theorem next_alu (hn : Next (env k d t) s r z) {o : AluOp} {a : Nat} {as : List (Src Reg)} {ns : List Nat} (hc : (env k d t).code[s.pc]? = some (none, .alu o a as)) (hs : as.mapM (s.val (env k d t)) = some ns) (ha : as.length = o.arity) (hu : sure o = true) :
    r = ⟨[], []⟩ ∧ z = (s.set a (o.apply ns)).adv := by
  have hu := sure_none hu ns
  have can : Can (env k d t) s (.alu o a as) := ⟨.all, .all (o.apply ns), ⟨[], []⟩, _, by simp [Instr.step, hs, ha, guard, (gives_apply hu).2 rfl]; rfl⟩
  rcases hn with hv | hf
  · obtain ⟨_, _, hr⟩ := took hc rfl hv
    simp only [Instr.step, hs, ha, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, hg, rfl, rfl⟩ := hr
    rw [(gives_apply hu).1 hg]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, hv⟩ := can.valid hc rfl
    exact (hf.noStep.2 _ _ hv).elim

/-- **What holds of a thread before each line**: `n` answers noted, part `pt` of the round. -/
structure Keep (t : Thread k) (n pt : Nat) (s : State) : Prop where
  rows : ∃ v < 3, Known s.pc t.2.val v s.regs
  pars : ∀ e ∈ parAt s.pc, s.regs e.1 = some ((n + e.2) % 2)
  zone : (zone s.pc).has t.2.val = true
  zero : (FA4Causal.zone s.pc).zero t.2.val = true → n = 0 ∧ pt = 0
  part : (part_ s.pc).2.1 ≤ pt ∧ pt ≤ (part_ s.pc).2.2

/-- What the first three meetings give, if they are heard rightly. -/
def Heard3 (t : Thread k) (s z : State) : Prop := s.pc = 22 ∨ s.pc = 25 ∨ s.pc = 26 → ∀ e ∈ tab, e.a = s.pc + 1 → z.regs e.r = some (e.v.at t.2.val 0)

theorem par_lt : ∀ p, ∀ e ∈ parAt p, e.2 < 2 := by
  have key : ∀ (l : List (Nat × Nat)), (l.all fun e => decide (e.2 < 2)) = true → ∀ e ∈ l, e.2 < 2 := fun l h e he => by simpa using List.all_eq_true.1 h e he
  intro p; refine key _ ?_
  unfold parAt
  repeat' (first | rfl | (cases Nat.blt p _ <;> simp only [Bool.cond_true, Bool.cond_false]))

section
variable {p p' : Nat}
theorem live_iff {e : Row} : e.live p = true ↔ e.a ≤ p ∧ p < e.b := by simp only [Row.live, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

theorem keepsRows_at (hp : p < 5840) {e : Row} (he : e ∈ tab) (h1 : e.a ≤ p) (h2 : p + 1 < e.b) : e.r ∉ Instr.dsts (line p).2 := by
  intro hm
  have h0 := lines_ok hp
  unfold lineOk_ at h0
  rw [Bool.and_eq_true] at h0
  have h3 := List.all_eq_true.1 h0.1 _ hm
  rw [List.all_eq_true.1 mask_ok e he] at h3
  rw [Bool.not_true, Bool.false_or] at h3
  have := List.all_eq_true.1 h3 e he
  rw [show Nat.beq e.r e.r = true from Nat.beq_refl _, show Nat.ble e.a p = true from Nat.ble_eq_true_of_le h1, show Nat.blt (p + 1) e.b = true from Nat.ble_eq_true_of_le h2] at this
  cases this

theorem edge_next (hp : p < 5839) (hx : (line p).2 ≠ .exit) (hb : ∀ j, line p ≠ (none, .bra j)) : ∃ b, edge p (p + 1) (line p) b = true ∧ ((∃ j g, line p = (g, .bra j)) → b = false) := by
  have h0 := lines_ok (p := p) (by omega)
  unfold lineOk_ at h0
  rw [Bool.and_eq_true] at h0
  have h1 := h0.2
  have hne : Nat.beq p 5839 = false := Bool.eq_false_iff.2 fun e => by have := Nat.eq_of_beq_eq_true e; omega
  generalize line p = l at h1 hx hb
  split at h1
  · exact (hb _ rfl).elim
  · rename_i g j
    simp only [Bool.and_eq_true] at h1
    exact ⟨false, h1.2, fun _ => rfl⟩
  · exact (hx rfl).elim
  · cases h1
  · cases h1
  · rename_i h2 h3 h4 h5 h6
    rw [hne, Bool.false_or] at h1
    refine ⟨true, h1, ?_⟩
    rintro ⟨j, g, e⟩
    cases g with
    | none => exact (hb _ e).elim
    | some g => exact (h3 _ _ e).elim
theorem edge_jump (hp : p < 5840) {j : Nat} {g : Guard Reg} (hl : line p = (g, .bra j)) : jumpsRows p j = true ∧ edge p j (line p) true = true := by
  have h0 := lines_ok hp
  unfold lineOk_ at h0
  rw [Bool.and_eq_true] at h0
  have h1 := h0.2
  rw [hl] at h1 ⊢
  cases g with
  | none => simpa only [Bool.and_eq_true] using h1
  | some g => simp only [Bool.and_eq_true] at h1; exact h1.1

theorem nbeq {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem any_nbeq {l : List Nat} {a : Nat} : l.any (Nat.beq a) = true ↔ a ∈ l := by simp only [List.any_eq_true, nbeq]; exact ⟨fun ⟨x, h, e⟩ => e ▸ h, fun h => ⟨a, h, rfl⟩⟩
theorem opt_any {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ y, o = some y ∧ f y = true := by cases o <;> simp_all

theorem zone_a (p : Nat) : zone p = zone (zone p).a := by
  unfold zone
  repeat' (first | rfl | (cases Nat.blt p _ <;> simp only [Bool.cond_true, Bool.cond_false]))
theorem part_a (p : Nat) : part_ p = part_ (part_ p).1 := by
  unfold part_
  repeat' (first | rfl | (cases Nat.blt p _ <;> simp only [Bool.cond_true, Bool.cond_false]))
theorem next_le {p pt : Nat} (h : pt ≤ 5) : next_ p pt ≤ 5 := by unfold next_; split <;> omega
theorem next_plain {p : Nat} (h : plain p = true) (pt : Nat) : next_ p pt = pt := by
  unfold plain at h
  rw [Bool.and_eq_true, Bool.and_eq_true, nbeq, nbeq, nbeq] at h
  unfold next_ at h ⊢
  split <;> simp_all
theorem late {p : Nat} (hp : p < 5840) : (plain p = true ∧ p ∉ noteLines) ∨ (zone p).none_ = 0 := by
  have := List.all_eq_true.1 letters_late p (List.mem_range.2 hp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', nbeq, ← Bool.not_eq_true, any_nbeq] at this
  exact this

/-- The warp, whether an answer is noted, the part of the round and the parities, along an edge that the thread goes. -/
theorem edge_keep (h : Setup k d q) (hK : Keep t n pt s) (hp : s.pc = p) (hp' : p < 5840) {tk : Bool} (he : edge p p' (line p) tk = true) (hr : ∀ x ∉ Instr.dsts (line p).2, z.regs x = s.regs x)
    (hg : (FA4Causal.zone p).a = (FA4Causal.zone p').a ∨ ∀ x b, (line p).1 = some (x, b) → ∀ y, s.regs x = some y → (y ≠ 0 ↔ tk = true))
    (alu : ∀ o a as ns, line p = (none, .alu o a as) → as.mapM (s.val (env k d t)) = some ns → as.length = o.arity → sure o = true → z.regs a = some (o.apply ns)) :
    (∀ e ∈ parAt p', z.regs e.1 = some ((noted_ p n + e.2) % 2)) ∧ (FA4Causal.zone p').has t.2.val = true ∧ ((FA4Causal.zone p').zero t.2.val = true → noted_ p n = 0 ∧ next_ p pt = 0) ∧
      (part_ p').2.1 ≤ next_ p pt ∧ next_ p pt ≤ (part_ p').2.2 := by
  have hx := h.tid t
  subst hp
  obtain ⟨⟨v, -, hk⟩, pars, zon, zer, par⟩ := hK
  simp only [edge, Bool.and_eq_true] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  have zero1 (e : (FA4Causal.zone s.pc).none_ = 1) : n = 0 ∧ pt = 0 := zer (by unfold Zone.zero; rw [e]; rfl)
  have pt4 : pt ≤ 5 := by
    have : ∀ p, (part_ p).2.2 ≤ 5 := by
      intro p; unfold part_
      repeat' (first | decide | (cases Nat.blt p _ <;> simp only [Bool.cond_true, Bool.cond_false]))
    exact par.2.trans (this _)
  have hz : (FA4Causal.zone p').has t.2.val = true ∧ ((FA4Causal.zone p').zero t.2.val = true → (FA4Causal.zone s.pc).zero t.2.val = true) := by
    rw [zoneTo, Bool.or_eq_true, nbeq] at h1
    rcases h1 with h1 | h1
    · rw [zone_a p', ← h1, ← zone_a]; exact ⟨zon, id⟩
    rcases hg with hg | hg
    · rw [zone_a p', ← hg, ← zone_a]; exact ⟨zon, id⟩
    have := List.all_eq_true.1 h1 _ (List.mem_range.2 hx)
    rw [zon, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    rcases this with h4 | h4
    · exfalso
      cases e : (line s.pc).1 with
      | none => rw [e] at h4; cases h4
      | some g =>
        obtain ⟨a, b⟩ := g
        rw [e] at h4
        obtain ⟨y, hy, h5⟩ := opt_any h4
        have := hg a b e y (row_known hk (ok_tid _ v) hy)
        cases tk <;> simp_all
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h4
      exact ⟨h4.1, fun h5 => by rcases h4.2 with h6 | h6 <;> simp_all⟩
  have keep0 (e : (FA4Causal.zone s.pc).zero t.2.val = true) : noted_ s.pc n = 0 ∧ next_ s.pc pt = 0 := by
    have hz := zer e
    rcases late hp' with ⟨a, b⟩ | a
    · rw [next_plain a, noted_, ite_eq_right (by rw [any_nbeq]; exact b)]; exact hz
    · unfold Zone.zero at e; rw [a] at e; cases e
  refine ⟨fun e he => ?_, hz.1, fun h5 => keep0 (hz.2 h5), ?_⟩
  · have hj := par_lt _ e he
    have h4 := List.all_eq_true.1 h3 e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, any_nbeq, nbeq] at h4
    rcases h4 with ((⟨h5, h6⟩ | ⟨⟨h5, h6⟩, h7⟩) | ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩) | ⟨⟨h5, h6⟩, h7⟩
    · obtain ⟨e', h7, h8⟩ := List.any_eq_true.1 h6
      rw [Bool.and_eq_true, nbeq, nbeq] at h8
      rw [hr _ h5, ← h8.1, pars e' h7, h8.2]
      unfold noted_
      by_cases hn : s.pc ∈ noteLines
      · rw [ite_eq_left (any_nbeq.2 hn), any_nbeq.2 hn, Bool.cond_true]; congr 1; omega
      · rw [ite_eq_right (by rw [any_nbeq]; exact hn), Bool.eq_false_iff.2 (fun h => hn (any_nbeq.1 h)), Bool.cond_false]
    · obtain ⟨e', h8, h9⟩ := List.any_eq_true.1 h7
      rw [Bool.and_eq_true, nbeq, nbeq] at h9
      rw [noted_, ite_eq_right (by rw [any_nbeq]; exact h5)]
      split at h6
      · rename_i a a' hl
        rw [Bool.and_eq_true, nbeq, nbeq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        have hv := pars e' h8
        rw [h9.1] at hv
        rw [alu _ _ _ [(n + e'.2) % 2, 1] hl (by simp [TState.val, hv]) rfl rfl, a_flip (Nat.mod_lt _ (by decide)) (by decide), h9.2]
        congr 1; omega
      · cases h6
    · obtain ⟨y, hy, h9⟩ := opt_any h8
      rw [nbeq] at h9
      rw [hr _ h5, row_known hk (ok_fixed _ v) hy, noted_, ite_eq_right (by rw [any_nbeq]; exact h6), (zero1 h7).1, ← h9]
      congr 1; omega
    · split at h7
      · rename_i a c hl
        rw [Bool.and_eq_true, nbeq, nbeq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        rw [alu _ _ _ [e.2] hl rfl rfl rfl, noted_, ite_eq_right (by rw [any_nbeq]; exact h5), (zero1 h6).1, a_mov]
        congr 1; omega
      · cases h7
  · unfold partTo at h2
    rw [part_a p']
    have hs := part_a s.pc
    generalize hA : part_ s.pc = A at h2 par hs
    generalize hB : part_ p' = B at h2 ⊢
    obtain ⟨a, lo, hi⟩ := A; obtain ⟨a', lo', hi'⟩ := B
    have hB' := part_a p'
    rw [hB] at hB'
    simp only at h2 par hs hB' ⊢
    rw [← hB']
    simp only [Bool.or_eq_true, Bool.and_eq_true, nbeq] at h2
    rcases h2 with (⟨rfl, h4⟩ | ⟨rfl, rfl⟩) | h4
    · rw [← hB'] at hs; cases hs; rw [next_plain h4]; exact par
    · exact ⟨Nat.zero_le _, next_le pt4⟩
    · have := List.all_eq_true.1 h4 pt (List.mem_range.2 (by omega))
      rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
      rcases this with h5 | h5
      · exfalso
        split at h5
        · rename_i h6
          rw [(zero1 h6).2] at h5; cases h5
        · simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq] at h5; exact h5 par
      · exact h5

/-- What the line before a row gives. -/
theorem row_given (h : Setup k d q) {v : Nat} (hv : v < 3) (hk : Known p t.2.val v s.regs) (hx : (FA4Causal.zone p).has t.2.val = true) (hp : s.pc = p) (hh : Heard3 t s z)
    (alu : ∀ o a as ns, line p = (none, .alu o a as) → as.mapM (s.val (env k d t)) = some ns → as.length = o.arity → sure o = true → z.regs a = some (o.apply ns))
    (mp : ∀ a b y, line p = (none, .mapa a b (.imm 0)) → s.val (env k d t) b = some y → y < 2 ^ 24 → z.regs a = some y) {e : Row} (he : e ∈ tab) (ha : e.a = p + 1) :
    (e.isRoot = false → z.regs e.r = some (e.v.at t.2.val v)) ∧ (e.isRoot = true → p ∈ restage ∧ ∃ y < 3, z.regs e.r = some y) ∧ (e.byTid = false → e.isRoot = false → p ∉ restage) := by
  have hx' := h.tid t
  have h0 := List.all_eq_true.1 rows_given e he
  unfold rowGiven at h0
  rw [ha, Nat.add_sub_cancel, show Nat.beq (p + 1) 0 = false from rfl, Bool.false_or] at h0
  have three : (tab.all fun e => !(Nat.beq e.a 23 || Nat.beq e.a 26 || Nat.beq e.a 27) || e.byTid) = true := by decide +kernel
  split at h0 <;> rename_i h1 h2
  · simp only [Bool.and_eq_true, nbeq, beq_iff_eq] at h0
    obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h0
    obtain ⟨ns, h6, h7⟩ := opt_any h5
    rw [nbeq] at h7
    refine ⟨fun _ => ?_, fun h8 => ?_, fun h8 => ?_⟩
    · rw [alu _ _ _ _ h1 (rowL_known h hk (ok_fixed _ v) h6) h3 h4, h7, h2]; rfl
    · rw [Row.isRoot, h2] at h8; cases h8
    · rw [Row.byTid, h2] at h8; cases h8
  · simp only [Bool.and_eq_true, nbeq, beq_iff_eq] at h0
    obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h0
    have h5 := List.all_eq_true.1 h5 _ (List.mem_range.2 hx')
    rw [hx, Bool.not_true, Bool.false_or] at h5
    obtain ⟨ns, h6, h7⟩ := opt_any h5
    rw [nbeq] at h7
    refine ⟨fun _ => ?_, fun h8 => ?_, fun h8 => ?_⟩
    · rw [alu _ _ _ _ h1 (rowL_known h hk (ok_tid _ v) h6) h3 h4, h7, h2]; rfl
    · rw [Row.isRoot, h2] at h8; cases h8
    · rw [Row.byTid, h2] at h8; cases h8
  · simp only [Bool.and_eq_true, nbeq, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, any_nbeq] at h0
    obtain ⟨⟨⟨⟨rfl, h3⟩, h4⟩, h9⟩, h5⟩ := h0
    have h5 := List.all_eq_true.1 h5 _ (List.mem_range.2 hv)
    obtain ⟨ns, h6, h7⟩ := opt_any h5
    rw [nbeq] at h7
    refine ⟨fun _ => ?_, fun h8 => ?_, fun _ _ => h9⟩
    · rw [alu _ _ _ _ h1 (rowL_known h hk (ok_stage _ v) h6) h3 h4, h7, h2]; rfl
    · rw [Row.isRoot, h2] at h8; cases h8
  · simp only [Bool.and_eq_true, nbeq, beq_iff_eq, any_nbeq] at h0
    obtain ⟨⟨⟨⟨rfl, h3⟩, h4⟩, h9⟩, h5⟩ := h0
    have h5 := List.all_eq_true.1 h5 _ (List.mem_range.2 hv)
    obtain ⟨ns, h6, h7⟩ := opt_any h5
    rw [Nat.blt_eq] at h7
    refine ⟨fun h8 => ?_, fun _ => ⟨h9, _, h7, alu _ _ _ _ h1 (rowL_known h hk (ok_stage _ v) h6) h3 h4⟩, fun _ h8 => ?_⟩ <;> (rw [Row.isRoot, h2] at h8; cases h8)
  · simp only [Bool.and_eq_true, nbeq, Nat.blt_eq] at h0
    obtain ⟨⟨rfl, h3⟩, h4⟩ := h0
    obtain ⟨y, h5, h6⟩ := opt_any h4
    rw [nbeq] at h6
    refine ⟨fun _ => ?_, fun h8 => ?_, fun h8 => ?_⟩
    · rw [mp _ _ _ h1 (rowS_known h hk (ok_fixed _ v) h5) (by omega), h2, ← h6]; rfl
    · rw [Row.isRoot, h2] at h8; cases h8
    · rw [Row.byTid, h2] at h8; cases h8
  · simp only [Bool.and_eq_true, nbeq, any_nbeq] at h0
    have h3 : p = 22 ∨ p = 25 ∨ p = 26 := by simpa using h0.2
    have h4 := List.all_eq_true.1 three e he
    have h5 : e.byTid = true := by
      rcases h3 with rfl | rfl | rfl <;> (rw [ha] at h4; simpa [Nat.beq] using h4)
    have h6 : e.isRoot = false := by
      unfold Row.byTid at h5; unfold Row.isRoot
      split at h5 <;> simp_all
    refine ⟨fun _ => ?_, fun h8 => (by rw [h6] at h8; cases h8), fun h8 => (by rw [h5] at h8; cases h8)⟩
    rw [hh (by rw [hp]; exact h3) e he (by rw [hp]; exact ha), ok_tid _ v e h5]
  · cases h0
end

/-- **The table goes on.** -/
theorem keep_next (h : Setup k d q) (hK : Keep t n pt s) (hn : Next (env k d t) s r z) (hh : Heard3 t s z) (hz : z.pc < 5840) : Keep t (noted_ s.pc n) (next_ s.pc pt) z := by
  obtain ⟨hp, hr, go⟩ := next_goes h hn
  have hc : (env k d t).code[s.pc]? = some (line s.pc) := h.code t (Nat.ble_eq_true_of_le hp)
  have alu : ∀ o a as ns, line s.pc = (none, .alu o a as) → as.mapM (s.val (env k d t)) = some ns → as.length = o.arity → sure o = true → z.regs a = some (o.apply ns) := fun o a as ns hl h1 h2 h3 => by
    rw [(next_alu hn (hc.trans (congrArg some hl)) h1 h2 h3).2]; simp [TState.adv, TState.set]
  have mp : ∀ a b y, line s.pc = (none, .mapa a b (.imm 0)) → s.val (env k d t) b = some y → y < 2 ^ 24 → z.regs a = some y := fun a b y hl h1 h2 => by
    have key : ∀ told pick, Instr.step (env k d t) s told pick (.mapa a b (.imm 0)) = some (⟨[], []⟩, (s.set a y).adv) := fun _ _ => by
      simp only [Instr.step, h1, show s.val (env k d t) (.imm 0) = some 0 from rfl, Option.bind_eq_bind, Option.bind_some, h.mapa t h2]; rfl
    have hc := hc.trans (congrArg some hl)
    rcases hn with hv | hf
    · obtain ⟨_, _, hr⟩ := took hc rfl hv
      cases (key _ _).symm.trans hr; simp [TState.adv, TState.set]
    · obtain ⟨_, _, hv⟩ := (show Can (env k d t) s _ from ⟨.all, .all, _, _, key _ _⟩).valid hc rfl
      exact (hf.noStep.2 _ _ hv).elim
  obtain ⟨v, hv, hk⟩ := hK.rows
  have same : ∀ {e : Row}, e.byTid = true → ∀ v', e.v.at t.2.val v' = e.v.at t.2.val v := fun {e} he v' => (ok_tid _ v' e he).symm.trans (ok_tid _ v e he)
  rcases go with e | ⟨e, e1, e2⟩ | ⟨j, g, e1, e2, e3⟩
  · omega
  · have hb : ∀ j, line s.pc ≠ (none, .bra j) := fun j hj => by obtain ⟨_, _, h, _⟩ := e2 _ _ hj; cases h
    obtain ⟨b, h1, h2⟩ := edge_next (p := s.pc) (by omega) e1 hb
    obtain ⟨a1, a2, a3, a4⟩ := edge_keep h hK rfl hp h1 hr (by
      by_cases hj : ∃ j g, line s.pc = (g, .bra j)
      · obtain ⟨j, g, hj'⟩ := hj
        refine .inr fun x b' hx y hy => ?_
        obtain ⟨x', b'', h3, h4⟩ := e2 _ _ hj'
        rw [hj'] at hx; cases h3; cases hx
        rw [h2 ⟨_, _, hj'⟩, h4 y hy]; simp
      · cases hl : (line s.pc).1 with
        | none => exact .inr fun x b' hx => by cases hx
        | some g =>
          have hm := lines_mine hp
          generalize line s.pc = l at hl hm hj e1
          obtain ⟨g', i⟩ := l
          obtain rfl : g' = some g := hl
          simp only [lineMine, Bool.and_eq_true] at hm
          have h3 := hm.2
          obtain ⟨x', b'⟩ := g
          refine .inl ?_
          cases i <;> first | exact (hj ⟨_, _, rfl⟩).elim | exact (e1 rfl).elim | exact nbeq.1 (Bool.and_eq_true_iff.1 h3).2) alu
    refine ⟨?_, by rw [e]; exact a1, by rw [e]; exact a2, by rw [e]; exact a3, by rw [e]; exact a4⟩
    have giv := fun {e' : Row} (he : e' ∈ tab) (ha : e'.a = s.pc + 1) => row_given (p := s.pc) h hv hk hK.zone rfl hh alu mp he ha
    -- a row that lived before the line keeps its number
    have old : ∀ {e' : Row}, e' ∈ tab → e'.live (s.pc + 1) = true → e'.a ≤ s.pc → z.regs e'.r = some (e'.v.at t.2.val v) := fun {e'} he hl ha => by
      rw [live_iff] at hl
      rw [hr _ (keepsRows_at hp he ha hl.2)]; exact hk e' he (live_iff.2 ⟨ha, by omega⟩)
    by_cases hs : s.pc ∈ restage
    · have h3 := List.all_eq_true.1 restage_ok.1 _ hs
      have h4 := List.all_eq_true.1 restage_ok.2 _ hs
      rw [beq_iff_eq, List.length_eq_one_iff] at h4
      obtain ⟨e0, h4⟩ := h4
      have new : ∀ {e' : Row}, e' ∈ tab → e'.live (s.pc + 1) = true → e'.byTid = false → e'.a = s.pc + 1 := fun {e'} he hl ht => by
        have h5 := List.all_eq_true.1 h3 _ he
        rw [live_iff] at hl
        rw [ht, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff] at h5
        rcases h5 with h5 | h5
        · have : ¬e'.a ≤ s.pc := fun h6 => by rw [Nat.ble_eq_true_of_le h6] at h5; cases h5
          omega
        · have : ¬s.pc + 1 < e'.b := fun h6 => by rw [show Nat.blt (s.pc + 1) e'.b = true from Nat.ble_eq_true_of_le h6] at h5; cases h5
          omega
      have hm : e0 ∈ tab.filter fun e => !e.byTid && e.live (s.pc + 1) := by rw [h4]; exact .head _
      obtain ⟨m1, m2⟩ := List.mem_filter.1 hm
      rw [Bool.and_eq_true, Bool.not_eq_true'] at m2
      obtain ⟨-, g2, g3⟩ := giv m1 (new m1 m2.2 m2.1)
      have root : e0.isRoot = true := by
        cases h5 : e0.isRoot with
        | true => rfl
        | false => exact (g3 m2.1 h5 hs).elim
      obtain ⟨-, y, hy, hy'⟩ := g2 root
      refine ⟨y, hy, fun e' he hl => ?_⟩
      rw [e] at hl
      cases ht : e'.byTid with
      | false =>
        have : e' ∈ tab.filter fun e => !e.byTid && e.live (s.pc + 1) := List.mem_filter.2 ⟨he, by rw [ht, hl]; rfl⟩
        rw [h4] at this
        obtain rfl := List.mem_singleton.1 this
        rw [hy']; unfold Row.isRoot at root; split at root
        · rename_i h5; rw [h5]; rfl
        · cases root
      | true =>
        rw [same ht y]
        have hl' := live_iff.1 hl
        rcases Nat.lt_or_ge s.pc e'.a with h5 | h5
        · refine (giv he (by omega)).1 ?_
          unfold Row.byTid at ht; unfold Row.isRoot; split at ht <;> simp_all
        · exact old he hl h5
    · refine ⟨v, hv, fun e' he hl => ?_⟩
      rw [e] at hl
      have hl' := live_iff.1 hl
      rcases Nat.lt_or_ge s.pc e'.a with h5 | h5
      · obtain ⟨g1, g2, -⟩ := giv he (by omega)
        cases hR : e'.isRoot with
        | true => exact (hs (g2 hR).1).elim
        | false => exact g1 hR
      · exact old he hl h5
  · obtain ⟨h1, h2⟩ := edge_jump hp e1
    obtain ⟨a1, a2, a3, a4⟩ := edge_keep h hK rfl hp h2 hr (.inr fun x b hx y hy => ⟨fun _ => rfl, fun _ => e3 x b (by rw [e1] at hx; exact hx) y hy⟩) alu
    refine ⟨⟨v, hv, fun e' he hl => ?_⟩, by rw [e2]; exact a1, by rw [e2]; exact a2, by rw [e2]; exact a3, by rw [e2]; exact a4⟩
    rw [e2] at hl
    have h3 := List.all_eq_true.1 h1 e' he
    rw [hl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h3
    have fr : ∀ x, z.regs x = s.regs x := fun x => hr x (by rw [e1]; exact List.not_mem_nil)
    rw [fr]
    rcases h3 with h3 | ⟨h3, h4⟩
    · exact hk e' he h3
    · obtain ⟨e'', m, h5⟩ := List.any_eq_true.1 h4
      simp only [Bool.and_eq_true, nbeq] at h5
      have := hk e'' m h5.2
      rw [h5.1.2] at this
      have at_ : ∀ {e : Row}, e.isRoot = true → e.v.at t.2.val v = v := fun {e} h => by unfold Row.isRoot at h; split at h <;> [(rename_i h6; rw [h6]; rfl); cases h]
      rw [this, at_ h5.1.1, at_ h3]
end Lachesis.FA4Causal
