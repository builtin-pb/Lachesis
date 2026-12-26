import Kernels.SparseScores.KeepLine
import Kernels.SparseScores.KeepPlain
import Proofs.Kit.Sym
import Proofs.Kit.Param
import Proofs.Kit.Input

/-! # What a thread issues, whatever it has read

A thread's registers are as the table has them, also when it was told a wrong span, or has failed and goes on; so each of its stores to global memory lies in the output, and no record writes a byte that stays.
-/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {g : Nat → Nat} {r : Rec} {p q : Nat}

theorem line_at (h : Setup k d) {g : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[s.pc]? = some (g, i)) : s.pc < 1848 ∧ line s.pc = (g, i) := by
  have hp : s.pc < 1848 := by have := (List.getElem?_eq_some_iff.1 hc).1; rwa [h.length t] at this
  exact ⟨hp, Option.some.inj ((h.code t (i := s.pc) (Nat.ble_eq_true_of_le hp)).symm.trans hc)⟩

theorem KeepAt.reads (hk : KeepAt k g s) {a : Src Nat} (ha : Pf.reads s.pc a = true) : ∃ v, s.val (env k d t) a = some v := by
  cases a with
  | imm | shared => exact ⟨_, rfl⟩
  | reg r => obtain ⟨v, hv⟩ := hk.any rfl ha; exact ⟨v, hv⟩
  | disp r w j => obtain ⟨v, hv⟩ := hk.any rfl ha; exact ⟨_, by simp only [TState.val, hv]; rfl⟩

/-- Such a line has a step wherever it has one with more registers, and leaves a number. -/
theorem gives_some (hk : KeepAt k g s) {gd : Guard Reg} {i : Instr Reg} (hc : (env k d t).code[s.pc]? = some (gd, i)) (hl : line s.pc = (gd, i)) (hg : gives s.pc = true) :
    (∀ (full : Nat → Option Nat) r b, (∀ r n, s.regs r = some n → full r = some n) → Valid (env k d t) { s with regs := full } r b → ∃ r b, Valid (env k d t) s r b) ∧
      ∀ r z, Valid (env k d t) s r z → ∀ x, (Instr.dsts i).contains x = true → ∃ v, z.regs x = some v := by
  unfold gives at hg; rw [hl] at hg
  split at hg
  · rename_i o x as he
    cases he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    obtain ⟨ns, hn⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := as) (f := s.val (env k d t)) fun a ha => by obtain ⟨v, hv⟩ := hk.reads (h3 a ha); rw [hv]; rfl)
    obtain ⟨y, hy⟩ := o.gives_total h1 ns
    refine ⟨fun _ _ _ _ _ => (show Can (env k d t) s (.alu o x as) from ⟨.all, .all y, ⟨[], []⟩, _, by simp [Instr.step, hn, h2, hy, guard]; rfl⟩).valid hc rfl, fun r z hv x' hx => ?_⟩
    obtain ⟨_, _, hs⟩ := took hc rfl hv
    simp only [Instr.step, hn, h2, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, _, rfl, rfl⟩ := hs
    simp only [Instr.dsts, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hx
    subst hx; exact ⟨_, by simp [TState.adv, TState.set]; rfl⟩
  · rename_i w n x a he
    cases he
    obtain ⟨v, hv⟩ := hk.reads (d := d) (t := t) hg
    refine ⟨fun full r b hf hv' => ?_, fun r z hv' x' hx => ?_⟩
    · have hv2 : TState.val (env k d t) { s with regs := full } a = some v := by
        cases a with
        | imm | shared => exact hv
        | reg r => exact hf _ _ hv
        | disp r w j =>
          simp only [TState.val] at hv ⊢
          cases hu : s.regs r with
          | none => rw [hu] at hv; cases hv
          | some u => rw [hu] at hv; rw [hf _ _ hu]; exact hv
      obtain ⟨_, _, hs⟩ := took (show (env k d t).code[({ s with regs := full } : State).pc]? = _ from hc) rfl hv'
      simp only [Instr.step, loadStep, hv2, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hs
      obtain ⟨ls, hls, -⟩ := hs
      exact progress_ld hc hv (by rw [hls]; rfl)
    · obtain ⟨_, _, y, -, -, -, rfl⟩ := valid_ld hc hv'
      simp only [Instr.dsts, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hx
      subst hx; exact ⟨y, by simp [TState.adv, TState.set]⟩
  · rename_i x y r' b' c' he
    cases he
    obtain ⟨v, hv⟩ := hk.any rfl hg
    refine ⟨fun full r b hf hv' => ?_, fun r z hv' x' hx => ?_⟩
    · obtain ⟨_, _, hs⟩ := took (show (env k d t).code[({ s with regs := full } : State).pc]? = _ from hc) rfl hv'
      simp only [Instr.step, TState.val, hf _ _ hv, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, Option.bind_eq_some_iff] at hs
      obtain ⟨_, hs1, -⟩ := hs
      refine (show Can (env k d t) s (.shfl .idx x y (.reg r') (.imm b') (.imm c') (.imm 4294967295)) from ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, .all, ?_⟩).valid hc rfl
      simp only [Instr.step, TState.val, hv, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask, hs1]
      exact ⟨_, _, rfl⟩
    · obtain ⟨_, _, hs⟩ := took hc rfl hv'
      simp only [Instr.step, TState.val, hv, Option.bind_eq_bind, Option.bind_some] at hs
      simp only [Instr.dsts, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx
      rcases Sym.meetStep_frame hs with ⟨s1, h1, rfl⟩ | rfl
      · obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h1
        simp only [TState.adv, TState.set]
        split
        · exact ⟨_, rfl⟩
        · rcases hx with rfl | rfl
          · exact ⟨_, ite_eq_left rfl⟩
          · contradiction
      · exact ⟨_, ite_eq_left (by simp [Instr.dsts, hx])⟩
  · cases hg

/-! ## Where a line leaves the thread -/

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
  case elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case barWarp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact meet h fun _ e => by cases e; rfl
  case tcWait => exact meet h fun _ e => by cases e; rfl
  all_goals first | (cases hi; done) | (cases hq; done)

theorem valid_pc (h : Setup k d) (hv : Valid (env k d t) s r z) : z.pc ∈ nexts s.pc ∨ z.pc = 1848 := by
  obtain ⟨g, i, hc, F⟩ := Warp.stepFacts hv
  obtain ⟨hp, hl⟩ := line_at h hc
  have next (hf : r.fails = false) : z.pc ∈ nexts s.pc ∨ z.pc = 1848 := by
    have hn := F.pc hf
    by_cases hb : ∃ j, i = .bra j
    · obtain ⟨j, rfl⟩ := hb
      left; unfold nexts; rw [hl]
      unfold Warp.nextPc at hn
      cases g with
      | none => cases hn; exact .head _
      | some b =>
        cases he : Guard.eval (env k d t) s (some b) with
        | none => rw [he] at hn; cases hn
        | some v =>
          rw [he] at hn
          cases v with
          | true => rw [← Option.some.inj hn]; exact .tail _ (.head _)
          | false => rw [← Option.some.inj hn]; exact .head _
    have hx : nexts s.pc = [s.pc + 1] := by
      unfold nexts; rw [hl]
      split
      · rename_i he; cases he; exact (hb ⟨_, rfl⟩).elim
      · rename_i he; cases he; exact (hb ⟨_, rfl⟩).elim
      · rfl
    unfold Warp.nextPc at hn
    split at hn
    · exact (hb ⟨_, rfl⟩).elim
    · exact (no_brx _ hp _ _ (by rw [hl])).elim
    · exact .inr ((Option.some.inj hn).symm.trans (h.length t))
    · cases hn
    · left; rw [hx, ← Option.some.inj hn]; exact .head _
    · cases hn
  cases hq : i.quiet with
  | true => exact next (hv.quiet hc hq)
  | false =>
    have hk := kinds _ hp
    rw [hl] at hk
    unfold Valid at hv; rw [hc] at hv
    rcases post_of_step hv with ⟨-, _, _, hs⟩ | ⟨-, rfl, -⟩
    · refine (fails_pc hk hq hs).imp (fun h1 => ?_) fun h1 => h1.trans (h.length t)
      rw [h1]; unfold nexts; rw [hl]
      split
      · rename_i he; cases he; cases hq
      · exact .head _
      · exact .head _
    · exact next rfl

theorem need_end : need 1848 = [] := by decide +kernel
theorem ivs_end (i : Nat) : within (ivs i) 1848 = false := by unfold ivs; split <;> rfl

/-- A line passed that changes its own registers alone, which hold some numbers where the table asks for it. -/
theorem KeepAt.pass (hk : KeepAt k g s) (hp : s.pc < 1848) (hs : special.contains s.pc = false) (hr : ∀ x, (Instr.dsts (line s.pc).2).contains x = false → z.regs x = s.regs x)
    (hd : ∀ x, (Instr.dsts (line s.pc).2).contains x = true → gives s.pc = true → ∃ v, z.regs x = some v) (hq : z.pc ∈ nexts s.pc ∨ z.pc = 1848) : KeepAt k g z := by
  rcases hq with hq | hq
  · have hc := (plains _ hp).resolve_left (by rw [hs]; decide) _ hq
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    have hu : upd g 99 (g 99) = g := by funext i; unfold upd; split <;> simp_all
    refine hu ▸ hk.move (f := 99) (u := g 99) rfl rfl h1 (hk.lt 99) hr (fun r hr hn => ?_) (by simp)
    have := List.all_eq_true.1 h2 r (List.contains_iff_mem.1 hn)
    simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨v, hv⟩ := hd r hr this.1
    exact ⟨v, hv, fun w hw => by rw [held_valued hw] at this; exact absurd this.2 (by decide)⟩
  · exact ⟨hk.lt, fun r hr => (by rw [hq, need_end] at hr; cases hr), fun i hi => (by rw [hq, ivs_end] at hi; cases hi)⟩
end
end Lachesis.SparseScores.Pf
