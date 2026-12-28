import Kernels.MoeGemmSecond.Foot
import Proofs.Kit.Warp.Arrivals
import Proofs.Kit.Sym

/-! # What a thread issues, whatever it has read

Register 1027 holds the place of the output's map wherever a line reads it, also in a thread that has failed and goes on; so every record that a thread issues has its accesses where `Low` says.
-/

namespace Lachesis.MoeGemmSecond
open Front Flow

/-- The registers that hold a number the text gives them, by line. -/
def need (p : Nat) : List Nat :=
  (if 7 ≤ p ∧ p < 1750 then [10] else []) ++ (if p = 1231 ∨ p = 1232 then [1024] else []) ++ (if p = 1232 ∨ p = 1233 then [1025] else []) ++ (if p = 1233 then [1026] else []) ++ if 1234 ≤ p ∧ p ≤ 1726 then [1027] else []
def held : Nat → Nat | 10 | 1024 => 2621440 | 1025 => 1 | _ => 2621440 + 4398046511104
/-- The lines that give them. -/
def gives : Nat → Option Nat | 6 => some 10 | 1230 => some 1024 | 1231 => some 1025 | 1232 => some 1026 | 1233 => some 1027 | _ => none
noncomputable def keeps (p q : Nat) : Bool := (need q).all fun r => (need p).contains r && !((Instr.dsts (line p).2).contains r) || (q == p + 1 && gives p == some r)
theorem keeps_all : ∀ p < 1750, keeps p (p + 1) = true ∧ ∀ q, (line p).2 = .bra q → keeps p q = true := by
  have : (List.range 1750).all (fun p => keeps p (p + 1) && match (line p).2 with | .bra q => keeps p q | _ => true) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [Bool.and_eq_true] at this
  exact ⟨this.1, fun q e => by have := this.2; rw [e] at this; exact this⟩
theorem outs_need : ∀ p < 1750, outs (line p).2 = true → 1027 ∈ need p := by
  have : (List.range 1750).all (fun p => !(outs (line p).2) || (need p).contains 1027) = true := by decide +kernel
  intro p hp h
  have := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [h] at this; simpa using this

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

structure Keep (s : State) : Prop where
  regs : ∀ r ∈ need s.pc, s.regs r = some (held r)

/-- The five lines have a step, and give what they should. -/
theorem gives_step (h : Setup k d) (hk : Keep s) {x : Nat} (hg : gives s.pc = some x) :
    (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → z = (s.set x (held x)).adv := by
  have one {o : AluOp} {as : List (Src Reg)} {ns : List Nat} (hp : Nat.blt s.pc 1750 = true) (hl : line s.pc = (none, .alu o x as)) (hs : as.mapM (s.val (env k d t)) = some ns) (ha : as.length = o.arity) (hu : o.unspec ns = none) (hv : o.apply ns = held x) :
      (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → z = (s.set x (held x)).adv := by
    have hc : (env k d t).code[s.pc]? = some (none, .alu o x as) := by rw [h.code t hp, hl]
    refine ⟨(show Can (env k d t) s (.alu o x as) from ⟨.all, .all (held x), ⟨[], []⟩, _, by simp [Instr.step, hs, ha, guard, (gives_apply hu).2 hv.symm]; rfl⟩).valid hc rfl, fun r z hv' => ?_⟩
    obtain ⟨_, _, hc⟩ := took hc rfl hv'
    simp only [Instr.step, hs, ha, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨_, hg, rfl, rfl⟩ := hc
    rw [(gives_apply hu).1 hg, hv]
  unfold gives at hg
  split at hg <;> cases hg <;> rename_i hp
  · exact one (o := .mov) (as := [.imm 2621440]) (ns := [2621440]) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl rfl rfl rfl
  · have := hk.regs 10 (by rw [hp]; decide)
    exact one (o := .sub 64) (as := [.reg 10, .imm 0]) (ns := [2621440, 0]) (by rw [hp]; rfl) (by rw [hp]; rfl) (by simp [TState.val, this, held]) rfl rfl rfl
  · have := hk.regs 1024 (by rw [hp]; decide)
    exact one (o := .setp .lt 64 false) (as := [.reg 1024, .imm 16777216]) (ns := [2621440, 16777216]) (by rw [hp]; rfl) (by rw [hp]; rfl) (by simp [TState.val, this, held]) rfl rfl rfl
  · have := hk.regs 1024 (by rw [hp]; decide)
    exact one (o := .add 64) (as := [.reg 1024, .imm 4398046511104]) (ns := [2621440, 4398046511104]) (by rw [hp]; rfl) (by rw [hp]; rfl) (by simp [TState.val, this, held]) rfl rfl rfl
  · have h1 := hk.regs 1026 (by rw [hp]; decide); have h2 := hk.regs 1025 (by rw [hp]; decide)
    exact one (o := .selp) (as := [.reg 1026, .imm 18446744073709551615, .reg 1025]) (ns := [2621440 + 4398046511104, 18446744073709551615, 1]) (by rw [hp]; rfl) (by rw [hp]; rfl) (by simp [TState.val, h1, h2, held]) rfl rfl rfl

theorem line_at (h : Setup k d) {g : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[s.pc]? = some (g, i)) : s.pc < 1750 ∧ line s.pc = (g, i) := by
  have hp : s.pc < 1750 := by
    have := (List.getElem?_eq_some_iff.1 hc).1
    change _ < d.body.length at this
    rw [h.dec.body] at this; simpa using this
  exact ⟨hp, Option.some.inj ((h.code t (i := s.pc) (Nat.ble_eq_true_of_le hp)).symm.trans hc)⟩

/-- A line passed keeps them, if it changes its own registers alone. -/
theorem Keep.pass (hk : Keep s) (hp : s.pc < 1750) (hx : gives s.pc = none ∨ ∃ x, gives s.pc = some x ∧ z.regs x = some (held x)) (hr : ∀ x ∉ Instr.dsts (line s.pc).2, z.regs x = s.regs x)
    (hq : z.pc = s.pc + 1 ∨ (line s.pc).2 = .bra z.pc ∨ z.pc = 1750) : Keep z := by
  refine ⟨fun x hm => ?_⟩
  have key (hc : keeps s.pc z.pc = true) : z.regs x = some (held x) := by
    have := List.all_eq_true.1 hc x hm
    rw [Bool.or_eq_true] at this
    rcases this with h1 | h1
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', ← Bool.not_eq_true] at h1
      rw [hr x h1.2]; exact hk.regs x h1.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases hx with hx | ⟨y, hy, hv⟩
      · rw [hx] at h1; cases h1.2
      · rw [hy] at h1; cases h1.2; exact hv
  rcases hq with hq | hq | hq
  · exact key (hq ▸ (keeps_all _ hp).1)
  · exact key ((keeps_all _ hp).2 _ hq)
  · rw [hq] at hm; cases hm

theorem need_dsts : ∀ p < 1750, ∀ r ∈ need p, r ∉ Instr.dsts (line p).2 := by
  have : (List.range 1750).all (fun p => (need p).all fun r => !(Instr.dsts (line p).2).contains r) = true := by decide +kernel
  intro p hp r hr hd
  have := List.all_eq_true.1 (List.all_eq_true.1 this p (List.mem_range.2 hp)) r hr
  rw [List.contains_iff_mem.2 hd] at this; cases this
theorem no_brx : ∀ p < 1750, ∀ x ts, (line p).2 ≠ .brx x ts := by
  have : (List.range 1750).all (fun p => match (line p).2 with | .brx .. => false | _ => true) = true := by decide +kernel
  intro p hp x ts e
  have := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [e] at this; cases this

theorem codeLen (h : Setup k d) : (env k d t).code.length = 1750 := by change d.body.length = _; rw [h.dec.body]; simp

theorem next_cases (h : Setup k d) {g : Guard Reg} {i : Instr Reg} {q : Nat} (hp : s.pc < 1750) (hl : line s.pc = (g, i)) (hn : Warp.nextPc (env k d t) s g i = some q) : q = s.pc + 1 ∨ (line s.pc).2 = .bra q ∨ q = 1750 := by
  unfold Warp.nextPc at hn
  split at hn
  · cases hn; exact .inr (.inl (by rw [hl]))
  · exact (no_brx _ hp _ _ (by rw [hl])).elim
  · cases hn; exact .inr (.inr (codeLen h))
  · cases hn
  · cases hn; exact .inl rfl
  · cases hn

/-- A line whose step may say that it failed leaves the thread at the next line, or, at a barrier, at the end. -/
theorem fails_pc {ev : Env Reg Loc} {i : Instr Reg} (hi : kind i = true) (hq : i.quiet = false) {told : Told} {pick : Pick} (h : Instr.step ev s told pick i = some (r, z)) : z.pc = s.pc + 1 ∨ z.pc = ev.code.length := by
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
  case alloc | dealloc =>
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
  case stmatrix =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    split at h <;> exact meet h fun _ e => by cases e <;> rfl
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case barWarp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case tcWait => exact meet h fun _ e => by cases e; rfl
  all_goals first | (cases hi; done) | (cases hq; done)

theorem valid_pc (h : Setup k d) (hv : Valid (env k d t) s r z) : z.pc = s.pc + 1 ∨ (line s.pc).2 = .bra z.pc ∨ z.pc = 1750 := by
  obtain ⟨g, i, hc, F⟩ := Warp.stepFacts hv
  obtain ⟨hp, hl⟩ := line_at h hc
  have next := fun hf => next_cases h hp hl (F.pc hf)
  cases hq : i.quiet with
  | true => exact next (hv.quiet hc hq)
  | false =>
    have hk := kinds _ hp
    rw [hl] at hk
    unfold Valid at hv; rw [hc] at hv
    rcases post_of_step hv with ⟨-, _, _, hs⟩ | ⟨-, rfl, -⟩
    · exact (fails_pc hk hq hs).imp_right fun h1 => .inr (h1.trans (codeLen h))
    · exact next rfl

theorem Keep.valid (h : Setup k d) (hk : Keep s) (hv : Valid (env k d t) s r z) : Keep z := by
  obtain ⟨g, i, hc, F⟩ := Warp.stepFacts hv
  obtain ⟨hp, hl⟩ := line_at h hc
  refine hk.pass hp ?_ (by rw [hl]; exact F.regs) (valid_pc h hv)
  cases hg : gives s.pc with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, rfl, by rw [(gives_step h hk hg).2 _ _ hv]; simp [TState.adv, TState.set]⟩

theorem gives_fails (h : Setup k d) (hk : Keep s) (no : Prog.NoStep (env k d t) s) : gives s.pc = none := by
  cases hg : gives s.pc with
  | none => rfl
  | some x => obtain ⟨⟨r, z, hv⟩, -⟩ := gives_step h hk hg; exact (no.2 r z hv).elim

theorem Keep.fails (h : Setup k d) (hk : Keep s) (hv : Fails (env k d t) s r z) : Keep z ∧ (r = .fail ⟨[], []⟩ ∨ ∃ s1 q b, Keep s1 ∧ Valid (env k d t) s1 q b ∧ r = q.fail) := by
  have hg := gives_fails h hk hv.noStep
  cases hv with
  | @error g i left hc no =>
    obtain ⟨hp, hl⟩ := line_at h hc
    refine ⟨hk.pass hp (.inl hg) (fun x hx => ?_) ?_, .inl rfl⟩
    · rw [hl] at hx; simp only [TState.past]; exact ite_eq_right hx
    · simp only [TState.past]; split
      · exact .inr (.inr (codeLen h))
      · exact .inl rfl
  | @unset g i r b full regs hc no fill does left =>
    obtain ⟨hp, hl⟩ := line_at h hc
    have k1 : Keep { s with regs := full } := ⟨fun x hx => fill x _ (hk.regs x hx)⟩
    exact ⟨hk.pass (z := { b with regs := regs }) hp (.inl hg) (by rw [hl]; exact left) (valid_pc (s := { s with regs := full }) (z := b) h does), .inr ⟨_, r, b, k1, does, rfl⟩⟩

theorem Keep.start (h : Setup k d) : Keep (env k d t).start := ⟨fun _ hx => (by cases hx)⟩

/-- **Each record that a thread issues is a step's**, but for a failure, and lies where the text's steps do. -/
theorem issued_at (h : Setup k d) {rs : List Rec} : ∀ {s : State}, Keep s → Prog.Later (env k d t) s rs → ∀ {i : Nat} {r : Rec}, rs[i]? = some r →
    (∃ q s0 s1, Valid (env k d t) s0 q s1 ∧ (∃ μ, Warp.Fp (Low k) (env k d t) s0 μ q) ∧ r.unit = q.unit ∧ ∀ {k' j : Nat} {e : Ev Loc}, e ≠ .fail → ((r.own[k']?).bind (·[j]?) = some e ↔ (q.own[k']?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ := by
  induction rs with
  | nil => intro s _ _ i r hi; simp at hi
  | cons r0 rs ih =>
    rintro s hk ⟨z, s1, hv, hl⟩ i r hi
    have good {s0 q b} (hk : Keep s0) (hv : Valid (env k d t) s0 q b) : ∃ μ, Warp.Fp (Low k) (env k d t) s0 μ q := foot h hv fun ho => by
      have hp : s0.pc < 1750 := by
        obtain ⟨g, i, hc, -⟩ := Warp.stepFacts hv; exact (line_at h hc).1
      exact hk.regs 1027 (outs_need _ hp ho)
    cases i with
    | zero =>
      obtain rfl : r0 = r := by simpa using hi
      rcases hv with hv | hf
      · exact .inl ⟨_, _, _, hv, good hk hv, rfl, fun _ => .rfl⟩
      · obtain rfl | ⟨s1, q, b, k1, hv, rfl⟩ := (hk.fails h hf).2
        · exact .inr rfl
        · exact .inl ⟨q, _, _, hv, good k1 hv, rfl, fun he => by simp [Warp.fail_at, he]⟩
    | succ i => exact ih (hv.elim (hk.valid h) fun hf => (hk.fails h hf).1) ⟨z, hl⟩ (by simpa using hi)

/-- Though its blocks are paired, only a meeting's own accesses are at a meeting's word. -/
theorem Setup.apart (h : Setup k d) : Warp.Apart k d := fun _ _ hL _ _ hr =>
  (issued_at h (Keep.start h) hL hr).imp_left fun ⟨q, s, _, _, ⟨_, hF⟩, hu, hq⟩ => ⟨q, s, _, hF.mono rfl rfl fun _ _ h => h.1, hu, hq⟩

theorem run_foot (h : Setup k d) {rs : List Rec} : ∀ {s z : State}, Keep s → Run (env k d t) s rs z → ∀ {i : Nat} {r : Rec}, rs[i]? = some r → ∃ s0 μ, Warp.Fp (Low k) (env k d t) s0 μ r := by
  induction rs with
  | nil => intro s z _ _ i r hi; simp at hi
  | cons r0 rs ih =>
    rintro s z hk ⟨s1, hv, hl⟩ i r hi
    cases i with
    | zero =>
      obtain rfl : r0 = r := by simpa using hi
      exact ⟨s, foot h hv fun ho => hk.regs 1027 (outs_need _ (by obtain ⟨g, i, hc, -⟩ := Warp.stepFacts hv; exact (line_at h hc).1) ho)⟩
    | succ i => exact ih (hk.valid h hv) hl (by simpa using hi)
end
end Lachesis.MoeGemmSecond
