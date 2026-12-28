import Kernels.MegaMhc.SafeWords
import Kernels.MegaMhc.Lines
import Kernels.MegaMhc.Lasts
import Kernels.MegaMhc.CellEnds
import Kernels.MegaMhc.Rounds

/-! # The word of a warp group's register requests is safe

A group's 128 lanes join a round at one line: on their way to their roles, and before Norm's tickets. The two groups of postprocess join one more between, at their loop's end, with their group's barrier before and after it. So all have joined a round before one joins the next (`Exec.register_rounds`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

def isRegs : Instr Nat → Bool | .setmaxnreg => true | _ => false
/-- Where a leg asks for registers, and at which line. -/
def Tag.regs : Tag → Option (Nat × Nat)
  | .go 0 _ | .go 1 _ | .go 2 _ | .go 3 _ => some (7, 469)
  | .go 4 _ => some (11, 3561) | .go 5 _ => some (11, 1635) | .go 6 _ => some (11, 2596) | .go 7 _ => some (13, 3697)
  | .goN => some (14, 3900)
  | .postOut 0 => some (1, 2593) | .postOut _ => some (1, 3556)
  | _ => none

set_option maxRecDepth 100000 in
private theorem regs_items : (Tag.all.all fun t => t.log.items.all fun it => !isRegs (lines it.pc).2 || it.on.isNone && decide (t.regs = some (it.o, it.pc))) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem regs_there : (Tag.all.all fun t => t.regs.elim true fun p => t.log.items.any fun it => Nat.beq it.o p.1 && Nat.beq it.pc p.2 && isRegs (lines it.pc).2) = true := by decide +kernel

theorem Tag.regs_lt {t : Tag} (h : t.ok = true) {o p : Nat} (hr : t.regs = some (o, p)) : o < t.log.len := by
  have h4 := List.all_eq_true.1 regs_there _ (Tag.mem_all _ h)
  rw [hr] at h4
  obtain ⟨it, h5, h6⟩ := List.any_eq_true.1 h4
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h6
  have e : it.o = o := h6.1.1
  rw [← e]; exact Tag.item_lt h h5

/-- The line of a group's round: to the roles, at postprocess' end, at Norm. -/
def regLine (g : Nat) : Nat → Nat
  | 0 => [469, 1635, 2596, 3561, 3697].getD g 0
  | 1 => bif Nat.beq g 1 then 2593 else 3556
  | _ => 3900

namespace Who
variable (u : Who)
/-- The leg that asks in round `l`. -/
def Reg (l : Nat) (j : Nat) (t : Tag) : Prop :=
  l = 0 ∧ u.w < 20 ∧ j = 6 ∧ t = u.goes ∨ l = 1 ∧ 4 ≤ u.w ∧ u.w < 12 ∧ j = 7 + u.turns ∧ t = .postOut (u.w / 4 - 1) ∨
    l = 2 ∧ (4 ≤ u.w ∧ u.w < 12 ∧ j = 8 + u.turns ∨ 20 ≤ u.w ∧ j = 7 + u.turns) ∧ ¬u.tasks ≤ 4 * u.b ∧ t = .goN

variable {u}
theorem reg_of {j : Nat} {y : Tag × Spot} (hw : u.w < 24) (h : u.sched j = some y) (hr : y.1.regs ≠ none) : ∃ l, u.Reg l j y.1 := by
  unfold sched at h
  split at h
  · rename_i hj
    cases h
    by_cases h6 : j = 6
    · subst h6
      refine ⟨0, .inl ⟨rfl, ?_, rfl, rfl⟩⟩
      by_contra h20
      apply hr
      change u.goes.regs = none
      unfold goes
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · exfalso
      interval_cases j <;> first | exact hr rfl | omega
  · split at h
    · exfalso; cases h
      unfold turn at hr
      simp only at hr
      (repeat' split at hr) <;> exact hr rfl
    · rename_i h7 ht
      unfold tail at h
      have key : ∀ {n : Nat}, u.gate n = some y → ¬u.tasks ≤ 4 * u.b ∧ n = 0 ∧ y.1 = .goN := by
        rintro (_ | n) h
        · unfold gate at h
          by_cases ht : u.tasks ≤ 4 * u.b
          · rw [ite_eq_left ht] at h; cases h; exact (hr rfl).elim
          · rw [ite_eq_right ht] at h; cases h; exact ⟨ht, rfl, rfl⟩
        · exfalso; change (if u.tasks ≤ 4 * u.b then if n = 0 then some (.exit, u.done) else none else u.round n) = _ at h; unfold round at h
          (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hr; (repeat' split at hr) <;> exact hr rfl)
      split at h
      · exfalso; (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hr; (repeat' split at hr) <;> exact hr rfl)
      · split at h
        · split at h
          · cases h; exact ⟨1, .inr (.inl ⟨rfl, by omega, by omega, by omega, rfl⟩)⟩
          · obtain ⟨h1, h2, h3⟩ := key h
            exact ⟨2, .inr (.inr ⟨rfl, .inl ⟨by omega, by omega, by omega⟩, h1, h3⟩)⟩
        · obtain ⟨h1, h2, h3⟩ := key h
          exact ⟨2, .inr (.inr ⟨rfl, .inr ⟨by omega, by omega⟩, h1, h3⟩)⟩

theorem Reg.sched {l j : Nat} {t : Tag} (h : u.Reg l j t) : ∃ a, u.sched j = some (t, a) := by
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, h1, h2, rfl, rfl⟩ | ⟨-, ⟨h1, h3, rfl⟩ | ⟨h1, rfl⟩, h2, rfl⟩
  · exact ⟨_, rfl⟩
  all_goals
    unfold Who.sched tail
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [show 7 + u.turns - 7 - u.turns = 0 by omega, ite_eq_left h2]; exact ⟨_, rfl⟩
  · rw [show 8 + u.turns - 7 - u.turns = 1 by omega, ite_eq_left h3]; unfold gate; rw [ite_eq_right (by decide), ite_eq_right h2]; exact ⟨_, rfl⟩
  · rw [show 7 + u.turns - 7 - u.turns = 0 by omega, ite_eq_right (by omega)]; unfold gate; rw [ite_eq_right h2]; exact ⟨_, rfl⟩

theorem Reg.line {l j : Nat} {t : Tag} (h : u.Reg l j t) : ∃ o, t.regs = some (o, regLine (u.w / 4) l) := by
  rcases h with ⟨rfl, h, -, rfl⟩ | ⟨rfl, h1, h2, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
  · unfold goes
    split
    · next h1 => rw [show u.w / 4 = 0 by omega]; rcases h1 with h1 | h1 <;> rw [h1] <;> exact ⟨_, rfl⟩
    split
    · rw [show u.w / 4 = 0 by omega]; exact ⟨_, rfl⟩
    split
    · rw [show u.w / 4 = 0 by omega]; exact ⟨_, rfl⟩
    split
    · have : u.w / 4 = 1 ∨ u.w / 4 = 2 := by omega
      rcases this with h | h <;> rw [h] <;> exact ⟨_, rfl⟩
    split
    · rw [show u.w / 4 = 3 by omega]; exact ⟨_, rfl⟩
    · rw [show u.w / 4 = 4 by omega]; exact ⟨_, rfl⟩
  · have : u.w / 4 = 1 ∨ u.w / 4 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- Lanes of one group ask in step. -/
theorem Reg.mate {v : Who} {l j : Nat} {t : Tag} (h : u.Reg l j t) (hb : v.b = u.b) (hw : v.w / 4 = u.w / 4) (ht : v.tasks = u.tasks) : ∃ j' t', v.Reg l j' t' := by
  rcases h with ⟨rfl, h, -, -⟩ | ⟨rfl, h1, h2, -, -⟩ | ⟨rfl, h, h2, -⟩
  · exact ⟨_, _, .inl ⟨rfl, by omega, rfl, rfl⟩⟩
  · exact ⟨_, _, .inr (.inl ⟨rfl, by omega, by omega, rfl, rfl⟩)⟩
  · rw [← ht, ← hb] at h2
    rcases h with ⟨h1, h3, -⟩ | ⟨h1, -⟩
    · exact ⟨_, _, .inr (.inr ⟨rfl, .inl ⟨by omega, by omega, rfl⟩, h2, rfl⟩)⟩
    · exact ⟨_, _, .inr (.inr ⟨rfl, .inr ⟨by omega, rfl⟩, h2, rfl⟩)⟩
theorem Reg.one {l l' j j' : Nat} {t t' : Tag} (h : u.Reg l j t) (h' : u.Reg l' j' t') : l = l' ↔ j = j' := by
  unfold Reg at h h'; omega
end Who

/-! ## What touches the word -/
section
variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {r : StepOut Loc} {i : Instr Nat}
/-- The surroundings without the register requests. -/
def spare (e : Env Nat Loc) : Env Nat Loc := { e with wg := none }
theorem spare_step (hi : isRegs i = false) (told : Lachesis.Told) (pick : Pick) : Instr.step (spare (env k t)) s told pick i = Instr.step (env k t) s told pick i := by
  have hv : TState.val (spare (env k t)) = TState.val (env k t) := rfl
  cases i <;> first | cases hi; done | rfl | (simp only [Instr.step, Cond.loop, iter, hv, close_same hv]; rfl)
include h
theorem free_wg (hi : isRegs i = false) (ht : Took (env k t) s i r s') (κ : Option Nat) (c g : Nat) : Free r (κ, .wg c g) := by
  obtain ⟨told, pick, ht⟩ := ht
  rw [← spare_step hi] at ht
  refine free_of (e' := spare (env k t)) (h.pair t) (h.no_multi (t := t)) ht (fun {wr} => ?_) fun m n => by rw [show (spare (env k t)).meet m n = (env k t).meet m n from rfl, env_meet]; simp
  rintro (⟨w, al, v, hl, -⟩ | ⟨b, hl⟩ | ⟨m, hl⟩ | hl | hl)
  · have := no_locate (k := k) (t := t) hl
    simp [Realizable.Layout.Data, Realizable.Cell, Realizable.Byte] at this
  · rw [show (spare (env k t)).bar b = (env k t).bar b from rfl, env_bar] at hl; simp at hl
  · rw [show (spare (env k t)).round m = (env k t).round m from rfl, env_round] at hl; simp at hl
  · rw [show (spare (env k t)).alloc = (env k t).alloc from rfl, h.alloc] at hl; simp at hl
  · cases hl
end

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)
abbrev _root_.Lachesis.MegaMhc.wgOf (κ c g : Nat) : Loc := (some κ, .wg c g)

/-- Step `i` of the thread asks for registers, in round `l`. -/
def Joining (u : Threads S) (i l : Nat) : Prop := ∃ j x o, W.tag u j = some x ∧ (W.who u).Reg l (j + (W.who u).skip) x.1 ∧ x.1.regs = some (o, regLine ((W.who u).w / 4) l) ∧ i = W.base u j + o
/-- The event of it. -/
def Joined (u : Threads S) (i l : Nat) (e : X.E) : Prop :=
  W.Joining u i l ∧ ∃ v, X.H.ev e = .own u (u, i) 2 (.acc ⟨[wgOf u.1.val u.2.1.val (u.2.2.val / 128)], .rmw .weak (.wg (regLine ((W.who u).w / 4) l) (u.2.2.val % 128) (2 ^ 128 - 1)) none v⟩)

variable {W}
theorem Joining.one {u : Threads S} {i i' l : Nat} (h : W.Joining u i l) (h' : W.Joining u i' l) : i = i' := by
  obtain ⟨j, x, o, h1, h2, h3, rfl⟩ := h
  obtain ⟨j', x', o', h1', h2', h3', rfl⟩ := h'
  obtain rfl : j = j' := by have := (h2.one h2').1 rfl; omega
  cases h1.symm.trans h1'
  cases h3.symm.trans h3'
  rfl
/-- Its record, where the line has a step. -/
theorem Joining.record {u : Threads S} {i l : Nat} (h : W.Joining u i l) (hi : i < (X.all u).length) (hh : X.Here u i) :
    Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) 0 false false (fun _ rest => ∃ v, rest = [[.acc ⟨[wgOf u.1.val u.2.1.val (u.2.2.val / 128)], .rmw .weak (.wg (regLine ((W.who u).w / 4) l) (u.2.2.val % 128) (2 ^ 128 - 1)) none v⟩]]) (X.all u)[i] := by
  obtain ⟨j, x, o, h1, h2, h3, rfl⟩ := h
  have h4 := List.all_eq_true.1 regs_there _ (Tag.mem_all _ (W.tag_ok u h1))
  rw [h3] at h4
  obtain ⟨it, h5, h6⟩ := List.any_eq_true.1 h4
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h6
  obtain ⟨⟨rfl, h7⟩, h8⟩ := h6
  have h9 := List.all_eq_true.1 (List.all_eq_true.1 regs_items _ (Tag.mem_all _ (W.tag_ok u h1))) it h5
  rw [h8, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h9
  have I := (W.leg u h1 (m := it.o) (by omega) (W.paid u _ hi.le hh)).item it h5 le_rfl hi
  have A := I.at_ (W.coded u) (W.next u hi) h9.1
  have hl : (lines it.pc).2 = .setmaxnreg := by revert h8; cases (lines it.pc).2 <;> simp [isRegs]
  rw [hl] at A
  have M := A.setmaxnreg (X.setup u.1)
  rw [I.pc.trans h7] at M
  exact M
theorem Joining.event {u : Threads S} {i l : Nat} (h : W.Joining u i l) (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) : ∃ e, W.Joined u i l e := by
  obtain ⟨ins, a, c, rest, h1, v, rfl⟩ := Guide.goes_well (W := W.toGuide) hi hh (W.paid u _ hi.le (hh.mono (Nat.le_succ _))) (fun v _ i' hi' hh _ => W.paid v i' hi'.le hh) (h.record hi (hh.mono (Nat.le_succ _))) nofun
  obtain ⟨e, he⟩ := Guide.own_ev hh (k := 2) (j := 0) (by rw [Guide.own_rec hi, h1]; rfl)
  exact ⟨e, h, v, he⟩
theorem Joined.one {u : Threads S} {i i' l : Nat} {a b : X.E} (h : W.Joined u i l a) (h' : W.Joined u i' l b) : a = b := by
  obtain ⟨h1, v, h2⟩ := h
  obtain ⟨h1', v', h2'⟩ := h'
  obtain rfl := h1.one h1'
  obtain ⟨r, n, hr, hx⟩ := Run.own_pos h2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨-, ins, ⟨-, p, q, rest, hrec, v1, rfl⟩ | ⟨-, hrec⟩⟩ := h1.record hi (Run.here h2)
  · exact (Run.own_one u hr (by rw [hrec]; rfl) h2 h2').1
  · rw [hrec] at hx; simp [missed] at hx

variable (W)
/-- **What touches the word**: a lane of the group that asks. -/
theorem wg_use {e : X.E} {κ : Fin S.launches.length} {c g : Nat} (hl : X.H.In e (wgOf κ c g)) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ u i l, u.1 = κ ∧ u.2.1.val = c ∧ u.2.2.val / 128 = g ∧ i < (X.all u).length ∧ W.Joined u i l e := by
  obtain ⟨name, -, -, hn, -⟩ := id X.he
  have lone : (sid S).Lone (wgOf κ.val c g) := Launches.lone nofun
  have ask : ∀ {u : Threads S} {n : Nat} {r : StepOut Loc}, X.Here u n → (X.all u)[n]? = some r → ¬Free r (wgOf κ c g) → ∃ l, W.Joining u n l := by
    intro u n r hh hr hF
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
    have hne : (X.all u)[n] ≠ ⟨[], []⟩ := fun h => hF (by rw [h]; exact ⟨by simp, by simp⟩)
    obtain ⟨j, x, it, h1, h2, rfl, I⟩ := W.item_of hi (W.paid u _ hi.le hh) hne
    have hr : isRegs (lines it.pc).2 = true := by
      by_contra hr
      obtain ⟨⟨g0, i0⟩, hc⟩ := next_line (W.next u hi)
      have hl := ((X.setup u.1).coded u.2 _ _ hc).1
      have hlt := (List.getElem?_eq_some_iff.1 hc).1
      rw [I.pc] at hl hlt
      have hlt : it.pc < tlen + 2 := by rw [(X.setup u.1).length] at hlt; split at hlt <;> omega
      have hl' : (lines it.pc).2 = i0 := by rw [← line_lines hlt, ← hl]
      rw [hl', Bool.not_eq_true] at hr
      exact hF (next_of (k := ⟨S, u.1⟩) (P := (Free · _)) ⟨by simp, by simp⟩ Free.fail hc (W.next u hi) fun ht => free_wg (X.setup u.1) hr ht ..)
    have h9 := List.all_eq_true.1 (List.all_eq_true.1 regs_items _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
    rw [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h9
    obtain ⟨l, h10⟩ := Who.reg_of (W.fits u).w h1 (by rw [h9.2]; nofun)
    obtain ⟨o, h11⟩ := h10.line
    have h12 := h11.symm.trans h9.2
    simp only [Option.some.injEq, Prod.mk.injEq] at h12
    exact ⟨l, j, x, it.o, h1, h10, by rw [h11, h12.1], rfl⟩
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | unit i0 b =>
    exfalso
    obtain ⟨u, i, n, j, r, b0, z, name, hr, h3, h4, h5, h6, -⟩ := Run.unit_pos he
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    injection h6 with h6 h9
    unfold Exec.In at hl
    rw [fp_unit he, h6] at hl
    replace hl := lone.mem.1 hl
    obtain ⟨l, hA⟩ := ask (Run.here h4) hr fun h => h.1 st (List.mem_of_getElem? h7) b0 (List.mem_of_getElem? h8) hl
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨-, ins, ⟨-, p, q, rest, hrec, -⟩ | ⟨-, hrec⟩⟩ := hA.record hi (Run.here h4) <;> rw [hrec] at h7 <;> simp [missed] at h7
  | own u r j x =>
    obtain ⟨i, n, rfl, -⟩ := Prog.own_name hn he
    obtain ⟨r, n, hr, hx⟩ := Run.own_pos he
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 hx
    cases x with
    | acc b =>
      unfold Exec.In at hl
      rw [fp_own he] at hl
      replace hl := lone.mem.1 hl
      obtain ⟨l, hA⟩ := ask (Run.here he) hr fun h => h.2 st (List.mem_of_getElem? h7) b (List.mem_of_getElem? h8) hl
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
      obtain ⟨-, ins, ⟨-, p, q, rest, hrec, v, rfl⟩ | ⟨-, hrec⟩⟩ := hA.record hi (Run.here he)
      · rw [hrec] at h7
        have one : ∀ {y : Ev Loc}, st = [y] → y = .acc b := fun h => by
          rw [h] at h8; rcases n with _ | n
          · exact Option.some.inj h8
          · simp at h8
        rcases j with _ | _ | _ | j
        · obtain rfl := Option.some.inj h7
          rcases n with _ | _ | n
          · cases h8
          · cases h8; have := List.mem_singleton.1 (show _ ∈ [_] from hl); simp [Job.own] at this
          · simp at h8
        · have := one (Option.some.inj h7).symm; cases this
          have := List.mem_singleton.1 (show _ ∈ [_] from hl); simp [Job.own] at this
        · have := one (Option.some.inj h7).symm; cases this
          have h9 := List.mem_singleton.1 (show _ ∈ [_] from hl)
          simp only [Prod.mk.injEq, Option.some.injEq, Loc.wg.injEq] at h9
          exact ⟨u, i, l, Fin.ext h9.1.symm, h9.2.1.symm, h9.2.2.symm, hi, hA, v, he⟩
        · simp [met] at h7
      · rw [hrec] at h7
        rcases j with _ | _ | j <;> simp [missed] at h7 <;> subst h7 <;> rcases n with _ | n <;> simp at h8
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm

/-- An event's round is one. -/
theorem _root_.Lachesis.MegaMhc.Ways.Joined.round {W : Ways X} {u v : Threads S} {i i' l l' : Nat} {e : X.E} (h : W.Joined u i l e) (h' : W.Joined v i' l' e) : u = v ∧ l = l' := by
  obtain ⟨h1, _, h2⟩ := h
  obtain ⟨h1', _, h2'⟩ := h'
  have h3 := h2.symm.trans h2'
  injection h3 with h3 h4
  subst h3
  have h4 : i = i' := congrArg Prod.snd h4
  refine ⟨rfl, ?_⟩
  obtain ⟨j, x, o, k1, k2, k3, rfl⟩ := h1
  obtain ⟨j', x', o', k1', k2', k3', k4⟩ := h1'
  obtain ⟨rfl, -⟩ := W.leg_one u k1 k1' (Tag.regs_lt (W.tag_ok u k1) k3) (Tag.regs_lt (W.tag_ok u k1') k3') (h4.symm ▸ k4)
  exact (k2.one k2').2 rfl

/-- **A round begins when those before are whole.** -/
theorem joined_first {v0 v : Threads S} {i0 i' l l' : Nat} {a0 b : X.E} (h0 : W.Joined v0 i0 l' a0) (h : W.Joined v i' l b) (hll : l' < l) (hs1 : v0.1 = v.1) (hs2 : v0.2.1.val = v.2.1.val) (hs3 : v0.2.2.val / 128 = v.2.2.val / 128) {n : Nat} (hn : n < 128) :
    ∃ u i a, u.1 = v.1 ∧ u.2.1.val = v.2.1.val ∧ u.2.2.val / 128 = v.2.2.val / 128 ∧ u.2.2.val % 128 = n ∧ W.Joined u i l' a ∧ X.H.co a b := by
  obtain ⟨⟨j, x, o, h1, h2, h3, rfl⟩, w0, hev⟩ := id h
  obtain ⟨j0, x0, _, -, h20, -⟩ := h0.1
  have hw := W.isW v; have hw0 := W.isW v0
  have h5 : 4 ≤ (W.who v).w ∧ (W.who v).w < 12 := by unfold Who.Reg at h2 h20; omega
  have hsk := W.skip_le v
  have h16 : (W.who v).w / 4 < 16 := by omega
  let c : BarId := ⟨(W.who v).w / 4, h16⟩
  -- its group's barrier, before
  obtain ⟨y, hy⟩ := Who.Reg.sched (u := W.who v) (l := 1) (.inr (.inl ⟨rfl, h5.1, h5.2, rfl, rfl⟩))
  have hy : W.tag v (7 + (W.who v).turns - (W.who v).skip) = some (.postOut ((W.who v).w / 4 - 1), y) := by unfold Guide.tag; rw [show 7 + (W.who v).turns - (W.who v).skip + (W.who v).skip = 7 + (W.who v).turns by omega]; exact hy
  have B : W.At v c (W.base v (7 + (W.who v).turns - (W.who v).skip) + 2 * (l - 1)) (l - 1) := ⟨_, _, hy, ⟨_, by omega, rfl, by change (W.who v).w / 4 = _; omega⟩, by unfold Who.Reg at h2; omega, rfl⟩
  have hB : W.base v (7 + (W.who v).turns - (W.who v).skip) + 2 * (l - 1) < W.base v j + o := by
    have hlen : 3 < (Tag.postOut ((W.who v).w / 4 - 1)).log.len := by
      have : (W.who v).w / 4 - 1 = 0 ∨ (W.who v).w / 4 - 1 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide +kernel
    have hl12 : l = 1 ∨ l = 2 := by unfold Who.Reg at h2; omega
    rcases hl12 with rfl | rfl
    · obtain rfl : j = 7 + (W.who v).turns - (W.who v).skip := by unfold Who.Reg at h2; omega
      cases h1.symm.trans hy
      have : o = 1 := by
        have : (W.who v).w / 4 - 1 = 0 ∨ (W.who v).w / 4 - 1 = 1 := by omega
        rcases this with h | h <;> dsimp only at h3 <;> rw [h] at h3 <;> exact (congrArg Prod.fst (Option.some.inj h3)).symm
      omega
    · have := W.base_lt v hy (j' := j) (by unfold Who.Reg at h2; omega)
      dsimp only at this; omega
  obtain ⟨r, -, hr, -⟩ := Run.own_pos hev
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨v0', v1, a1, q, g1, g2⟩ := B.events (by omega) ((Run.here hev).mono hB)
  obtain ⟨a2, ⟨u, i, v2, f1, f2, f3, f4, D⟩, -⟩ := ((W.bar_rules.good X.ha q).wait (w := ⟨v.1, v.2.1.val, c⟩) (m := l - 1 + 1) ⟨v, _, l - 1, v0', v1, a1, rfl, rfl, B, rfl, g1, g2⟩).reached (l - 1) (Nat.lt_succ_self _) n (by exact hn)
  have f5 : u.2.2.val / 128 = (W.who v).w / 4 := f3.warp.1
  have f6 : v.2.2.val / 128 = (W.who v).w / 4 := B.warp.1
  have hu := W.isW u
  have hwu : (W.who u).w / 4 = (W.who v).w / 4 := by omega
  -- the lane's own asking, before the barrier
  obtain ⟨ju, z, k1, ⟨g, k2, k3, k4⟩, -, k5⟩ := id f3
  obtain ⟨k6, k7, k8, -⟩ := (W.who u).post_at k1 k3
  obtain ⟨j1, t1, hR⟩ := h20.mate (v := W.who u) (by rw [W.isB, W.isB, f2, hs2]) (by omega) (by unfold Who.tasks Who.rows; rw [W.isPrm, W.isPrm, f1, hs1])
  obtain ⟨o1, k9⟩ := hR.line
  obtain ⟨z1, k10⟩ := hR.sched
  have hsu := W.skip_le u
  have hj1 : j1 = 6 ∨ j1 = 7 + (W.who u).turns ∧ l' = 1 ∧ l = 2 := by unfold Who.Reg at hR h2; omega
  have k10 : W.tag u (j1 - (W.who u).skip) = some (t1, z1) := by unfold Guide.tag; rw [show j1 - (W.who u).skip + (W.who u).skip = j1 by omega]; exact k10
  have hA : W.Joining u (W.base u (j1 - (W.who u).skip) + o1) l' := ⟨_, _, o1, k10, by rw [show j1 - (W.who u).skip + (W.who u).skip = j1 by omega]; exact hR, k9, rfl⟩
  have k12 := Tag.regs_lt (W.tag_ok u k10) k9
  dsimp only at k12
  have k13 : W.base u (j1 - (W.who u).skip) + o1 < i := by
    rcases hj1 with rfl | ⟨rfl, rfl, rfl⟩
    · have := W.base_lt u k10 (j' := ju) (by omega)
      dsimp only at this; omega
    · obtain rfl : ju = 7 + (W.who u).turns - (W.who u).skip := by omega
      cases k1.symm.trans k10
      dsimp only at k3
      subst k3
      have : o1 = 1 := by
        have : g = 0 ∨ g = 1 := by omega
        rcases this with rfl | rfl <;> exact (congrArg Prod.fst (Option.some.inj k9)).symm
      omega
  have hiu := (List.getElem?_eq_some_iff.1 (Run.own_pos D).choose_spec.choose_spec.1).1
  obtain ⟨a, E⟩ := hA.event (by omega) ((Run.here D).mono (by omega))
  obtain ⟨-, w1, E'⟩ := id E
  refine ⟨u, _, a, f1, f2, f5.trans f6.symm, f4.symm, E, ?_⟩
  have hb := W.bar_cross (u := u) (u' := v) f1.symm f2.symm f3 B E' hev (by omega) (by omega) (.inl (by simp [Exec.tcgen05, E'])) (.inl (by simp [Exec.tcgen05, hev]))
  have hf : [wgOf u.1.val u.2.1.val (u.2.2.val / 128)] = [wgOf v.1.val v.2.1.val (v.2.2.val / 128)] := by rw [f5.trans f6.symm, f2, show u.1.val = v.1.val from congrArg Fin.val f1]
  have hov : X.H.fp a = X.H.fp b := by rw [fp_own E', fp_own hev]; exact congrArg (List.map (sid S).byte) hf
  refine X.ha.co_of_cause (by simp [Exec.Writes, acc?, E', Op.writes]) (by simp [Exec.Writes, acc?, hev, Op.writes]) ⟨(sid S).byte (wgOf v.1.val v.2.1.val (v.2.2.val / 128)), ?_, ?_⟩ ?_ ?_
  · rw [Exec.In, hov, fp_own hev]; exact List.mem_singleton_self _
  · rw [Exec.In, fp_own hev]; exact List.mem_singleton_self _
  · rintro rfl
    exact absurd (E.round h).2 (by omega)
  · exact X.ha.base_cause hb (proxy_own E' (by simp)) (proxy_own hev (by simp)) (by rw [address_own E', address_own hev]; exact congrArg _ hf)

include W in
/-- **The word of a warp group's register requests.** -/
theorem safe_wg (κ : Fin S.launches.length) (c g : Nat) {done : Prop} (left : done → ∀ u, X.Left u) : X.H.Protected (wgOf κ c g) done := by
  classical
  have lone : (sid S).Lone (wgOf κ c g) := Launches.lone nofun
  have use {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (wgOf κ c g)) := W.wg_use hl hi hm
  have fp {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (wgOf κ c g)) : X.H.Reads e ∧ X.H.obj e = true ∧ X.H.fp e = [wgOf κ c g] := by
    obtain ⟨u, i, l, rfl, rfl, rfl, -, -, v, h⟩ := use hi hm hl
    exact ⟨by simp [Exec.Reads, acc?, h, Op.reads], by simp [Exec.obj, acc?, h, Op.obj, Upd.obj], by rw [fp_own h]; simp [Ev.fp, lone.byte]⟩
  let P (e : X.E) : Prop := ¬X.H.IsInit e ∧ X.H.IsMemOp e ∧ X.H.In e (wgOf κ c g)
  have fin : {e | P e}.Finite := (Prog.ExecutesUpTo.finite_noninitial X.he).subset fun e h => h.1
  let A := fin.toFinset
  have mem {e : X.E} : e ∈ A ↔ P e := by simp [A]
  have pick : ∀ e, ∃ (u : Threads S) (i l : Nat), P e → u.1 = κ ∧ u.2.1.val = c ∧ u.2.2.val / 128 = g ∧ i < (X.all u).length ∧ W.Joined u i l e := fun e => by
    by_cases h : P e
    · obtain ⟨u, i, l, h⟩ := use h.1 h.2.1 h.2.2; exact ⟨u, i, l, fun _ => h⟩
    · exact ⟨⟨κ, ⟨0, by rw [show S.launches[κ].ℓ.nctas = 148 from (X.setup κ).nctas]; decide⟩, ⟨0, by rw [show S.launches[κ].ℓ.nthreads = 768 from (X.setup κ).nthreads]; decide⟩⟩, 0, 0, fun h' => (h h').elim⟩
  choose th pos late hP using pick
  have same {u v : Threads S} (h1 : u.1 = v.1) (h2 : u.2.1.val = v.2.1.val) (h3 : u.2.2.val = v.2.2.val) : u = v := by
    obtain ⟨κ1, c1, t1⟩ := u; obtain ⟨κ2, c2, t2⟩ := v
    dsimp only at h1; subst h1
    obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; rfl
  have join {u : Threads S} {i l : Nat} {e : X.E} (h : W.Joined u i l e) (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h3 : u.2.2.val / 128 = g) : e ∈ A ∧ th e = u ∧ late e = l := by
    obtain ⟨-, v, he⟩ := id h
    have hm : P e := by
      subst h1 h2 h3
      exact ⟨not_init_own he, .inr (by simp [Exec.Writes, acc?, he, Op.writes]), by rw [Exec.In, fp_own he]; simp [Ev.fp, lone.byte]⟩
    exact ⟨mem.2 hm, ((hP e hm).2.2.2.2.round h)⟩
  have wit := Exec.register_rounds X.ha (l := wgOf κ c g) (A := A) (site := regLine g) (mask := 2 ^ 128 - 1) (bit := fun e => (th e).2.2.val % 128) (late := late) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨w1, w2⟩ := wit
    refine .resource (by rw [X.own_space]; rfl) (fun hm hi hl => ⟨(fp hi hm hl).1, (fp hi hm hl).2.1⟩)
      (fun ha hb ia ib la lb => .inr ⟨(fp ia ha la).2.1, (fp ib hb lb).2.1, fun l => by rw [Exec.In, Exec.In, (fp ia ha la).2.2, (fp ib hb lb).2.2]⟩)
      (fun {a} hi hl op hop => w1 a (mem.2 ⟨hi, acc_mem hop |>.2, hl⟩) op hop) fun dn a hw hi hl hlast => ?_
    rw [w2 ?_ a (mem.2 ⟨hi, .inr hw, hl⟩) hlast]; · rfl
    intro a ha b hb
    obtain ⟨h1, h2, h3, -, ⟨j, x, o, k1, k2, k3, k4⟩, -⟩ := hP a (mem.1 ha)
    have hb : b < 128 := by
      by_contra h; rw [Nat.testBit_two_pow_sub_one] at hb; simp at hb; omega
    have hw : (W.who (th a)).w / 4 = g := by rw [W.isW]; omega
    have hB := W.isB (th a)
    have hw24 := (W.fits (th a)).w
    obtain ⟨v, v1, v2, v3, v4⟩ := W.thread κ (b := c) (w := 4 * g + b / 32) (l := b % 32) (by have := (W.fits (th a)).b; omega) (by omega) (by omega)
    have e1 := W.isW v; have e2 := W.isL v; have e3 := W.isB v
    have ht : (W.who v).tasks = (W.who (th a)).tasks := by
      unfold Who.tasks Who.rows; rw [W.isPrm, W.isPrm, v1, h1]
    obtain ⟨j', t', R⟩ := k2.mate (v := W.who v) (by omega) (by omega) ht
    obtain ⟨o', k9⟩ := R.line
    obtain ⟨z, k10⟩ := R.sched
    have hsk := W.skip_le v
    have hj : (W.who v).skip ≤ j' := by unfold Who.Reg at R; omega
    have k10 : W.tag v (j' - (W.who v).skip) = some (t', z) := by unfold Guide.tag; rw [Nat.sub_add_cancel hj]; exact k10
    have hA : W.Joining v (W.base v (j' - (W.who v).skip) + o') (late a) := ⟨_, _, o', k10, by rw [Nat.sub_add_cancel hj]; exact R, k9, rfl⟩
    obtain ⟨n, h5, h6, h7⟩ := W.whole_leg (left dn v) k10 (by rintro h; dsimp only at h; rw [h] at k9; cases k9)
    have h8 := Tag.regs_lt (W.tag_ok v k10) k9
    dsimp only at h5 h8
    obtain ⟨e, E⟩ := hA.event (by omega) (h7.mono (by omega))
    obtain ⟨m1, m2, m3⟩ := join E v1 (by omega) (by omega)
    exact ⟨e, m1, m3, by rw [m2]; omega⟩
  · rintro w ⟨l', v, he⟩ hl
    obtain rfl : wgOf κ c g = l' := by simpa [Exec.In, Exec.fp, he] using hl
    rw [show X.H.wv w = v by simp [Exec.wv, he], X.he.initial_value he]
    change ((some κ.val).bind (S.launches[·]?)).elim Val.leftover (fun g' => g'.ℓ.init g'.d (.wg c g)) = _
    rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]; rfl
  · intro w hw hl
    by_cases hi : X.H.IsInit w
    · exact .inl hi
    · exact .inr (mem.2 ⟨hi, .inr hw, hl⟩)
  · intro a ha
    obtain ⟨h1, h2, h3, -, -, v, h4⟩ := hP a (mem.1 ha)
    have hw : (W.who (th a)).w / 4 = g := by rw [W.isW]; omega
    refine ⟨th a, (th a, pos a), 2, v, ?_⟩
    rw [h4, hw, h2, h3, show (th a).1.val = κ.val from congrArg Fin.val h1]
  · intro a _
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (Nat.mod_lt _ (by decide))
  · intro a ha b hb hl hbit
    obtain ⟨h1, h2, h3, -, h4⟩ := hP a (mem.1 ha)
    obtain ⟨g1, g2, g3, -, g4⟩ := hP b (mem.1 hb)
    have := same (h1.trans g1.symm) (h2.trans g2.symm) (by omega)
    rw [← this, ← hl] at g4
    exact h4.one g4
  · intro a0 ha0 b hb hlt n hn
    obtain ⟨h1, h2, h3, -, h4⟩ := hP a0 (mem.1 ha0)
    obtain ⟨g1, g2, g3, -, g4⟩ := hP b (mem.1 hb)
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hn
    obtain ⟨u, i, a, k1, k2, k3, k4, k5, k6⟩ := W.joined_first h4 g4 hlt (h1.trans g1.symm) (h2.trans g2.symm) (h3.trans g3.symm) hn
    obtain ⟨m1, m2, m3⟩ := join k5 (k1.trans g1) (k2.trans g2) (k3.trans g3)
    exact ⟨a, m1, m3, by rw [m2]; exact k4, k6⟩
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.safe_wg
