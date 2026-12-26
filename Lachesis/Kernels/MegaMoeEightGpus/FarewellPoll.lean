import Kernels.MegaMoeEightGpus.Polls
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.Heard

import Proofs.Kit.Loops

/-! # The polls: what one records, and which numbers end it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {b : β} : (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff
section
variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec}
/-- A poll on global memory whose body runs on every number `z`, to `S z`, where register `x` that says whether to go on holds `f z`: it records a read of the word that may go on and one that ends it, and it ends on the numbers for which `f` is 0. -/
theorem Nx.rec_spin (N : Nx e ρ s r s') {sm : Strength Rd} {w u x v : Nat} {a : Src Nat} {body : LoopBody Nat} {l : List Loc} {S : Nat → State} {f : Nat → Nat} (hl : line s.pc = (none, .spin sm (.sp .global) w u a body x true)) (hv : Valid e s r s')
    (ha : s.val e a = some v) (hb : e.bytes (.sp .global) w w v = some l) (hm : x ∈ u :: body.map (·.2.1)) (hS : ∀ z, iter e s u body z = some (S z)) (hf : ∀ z, (S z).regs x = some (f z)) :
    ∃ (c : Cond) (u0 u1 : Val) (pk : Nat), r = ⟨[[.acc ⟨l, .read sm (.test c) u0⟩], [.acc ⟨l, .read sm (.wait c) u1⟩]], []⟩ ∧ (∀ z, c.eval (.num z) = some (f z == 0)) ∧ (∃ b q, c = .exits b q true) ∧ s' = (S (u1.loaded w pk)).adv := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := binds.1 h; obtain ⟨v', e1, h⟩ := h
  rw [ha] at e1; cases e1
  replace h := binds.1 h; obtain ⟨l', e2, h⟩ := h
  rw [hb] at e2; cases e2
  replace h := binds.1 h; obtain ⟨c, e3, h⟩ := h
  replace h := binds.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨c, _, _, pick.num 1, h1.symm, fun z => ?_, ?_, ?_⟩
  · rw [Cond.loop_iter e3 hm z, hS, Option.bind_some, hf]
    cases f z <;> rfl
  · exact Cond.loop_exits e3
  · rw [← h2, hS]; rfl

/-- A body of two lines: the number read is put together with another, and that is compared. -/
theorem iter_two {u x y m n : Nat} {b : Src Nat} {o : AluOp} {c : Cmp} {w : Nat} {sg : Bool} (ho : o.arity = 2) (hu : ∀ z, o.unspec [z, n] = none) (hb : ∀ z, (s.set u z).val e b = some n) (hy : y ≠ u ∧ x ≠ u) (z : Nat) :
    iter e s u [(o, y, [.reg u, b]), (.setp c w sg, x, [.reg y, .imm m])] z = some (((s.set u z).set y (o.apply [z, n])).set x (AluOp.apply (.setp c w sg) [o.apply [z, n], m])) := by
  have h1 : (s.set u z).val e (.reg u) = some z := by simp [TState.val, TState.set]
  have h2 : ∀ q, ((s.set u z).set y q).val e (.reg y) = some q := fun q => by simp [TState.val, TState.set]
  simp only [iter, runBody, List.mapM_cons, List.mapM_nil, h1, hb, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ho, hu, guard, List.length_cons, List.length_nil, Option.isNone_none, and_self, ite_true]
  rfl
end

theorem sgn_int (n : Nat) : (n % 2 ^ 32 < 2 ^ 31 ∧ toInt 32 n = (n % 2 ^ 32 : Nat)) ∨ (2 ^ 31 ≤ n % 2 ^ 32 ∧ toInt 32 n = (n % 2 ^ 32 : Nat) - 4294967296) := by
  by_cases h : n % 2 ^ 32 < 2 ^ 31
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨by omega, (ite_eq_right h).trans (by norm_num)⟩
theorem sgn_gt (n : Nat) : AluOp.apply (.setp .gt 32 true) [n, 4294967295] = if n % 2 ^ 32 < 2 ^ 31 then 1 else 0 := by
  have h1 : AluOp.apply (.setp .gt 32 true) [n, 4294967295] = if decide (toInt 32 4294967295 < toInt 32 n) = true then 1 else 0 := rfl
  rw [h1, show toInt 32 4294967295 = -1 by decide]
  refine if_congr ?_ rfl rfl
  have := Nat.mod_lt n (show 0 < 2 ^ 32 by decide)
  rw [decide_eq_true_eq]
  rcases sgn_int n with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h2] <;> omega
theorem xor_iff (P A B : Prop) [Decidable P] [Decidable A] [Decidable B] (h : decide P = (decide A ^^ decide B)) : P ↔ ¬(A ↔ B) := by
  by_cases a : A <;> by_cases b : B <;> by_cases p : P <;> simp_all
/-- The top bit of `x xor y` says whether theirs differ. -/
theorem xor_bit (x y : Nat) : AluOp.apply (.xor 32) [x, y] % 2 ^ 32 < 2 ^ 31 ↔ (2 ^ 31 ≤ x % 2 ^ 32 ↔ 2 ^ 31 ≤ y % 2 ^ 32) := by
  have bit : ∀ n : Nat, (n % 2 ^ 32).testBit 31 = decide (2 ^ 31 ≤ n % 2 ^ 32) := fun n => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    have := Nat.mod_lt n (show 0 < 2 ^ 32 by decide); omega
  have e : AluOp.apply (.xor 32) [x, y] % 2 ^ 32 = x % 2 ^ 32 ^^^ y % 2 ^ 32 := by
    have h : AluOp.apply (.xor 32) [x, y] = (x ^^^ y) % 2 ^ 32 := rfl
    rw [h, Nat.mod_mod, Nat.xor_mod_two_pow]
  have h : (x % 2 ^ 32 ^^^ y % 2 ^ 32) < 2 ^ 32 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have b := Nat.testBit_xor (x % 2 ^ 32) (y % 2 ^ 32) 31
  rw [bit x, bit y, Nat.testBit_eq_decide_div_mod_eq] at b
  rw [e]
  generalize x % 2 ^ 32 ^^^ y % 2 ^ 32 = q at *
  have h3 : (q / 2 ^ 31 % 2 = 1) ↔ ¬q < 2 ^ 31 := by omega
  have b := (xor_iff _ _ _ b)
  rw [h3] at b; exact not_iff_not.1 b

/-- A wait on a word of a rank's buffer has its step: its loop runs on every number. -/
theorem World.spin_valid {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hlt : W.pc t i < 6503) {g : Guard Nat} {sm : Strength Rd} {w u : Nat} {a : Src Nat} {body : LoopBody Nat} {x : Nat} {pos : Bool} (hl : line (W.pc t i) = (g, .spin sm (.sp .global) w u a body x pos)) {q o : Nat} (hq : q < 8) (h0 : 0 < w) (hw : w ∣ 128) (ho : o + w ≤ At.size) (ho' : o % w = 0) (ha : (W.st t i).val (env k t) a = some (C.buffer k.r q + o)) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  refine poll_valid hi hp hlt hl ⟨_, ha, q, hq, Nat.le_add_right .., by omega, ?_, h0⟩
  obtain ⟨m, hm⟩ := hw.trans (W.set.buf_low hq).2
  rw [hm, Nat.mul_add_mod]; exact ho'
end Lachesis.MegaMoeEightGpus
