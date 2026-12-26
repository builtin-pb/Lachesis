import Kernels.MegaMoe.Farewell3
import Proofs.Kit.Counter

/-! # The blocks' two meetings: a word that 148 atoms turn

Thread 0 of a block's warps 0 to 3, or of its warps 8 to 15, adds to a word: 2^31 - 147 in block 0 and 1 in every other. So bit 31 turns with the last of the 148 atoms, whichever it is, and whoever has seen it turn has heard them all. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What a block adds. -/
def inc (c : Nat) : Nat := if c = 0 then 2147483501 else 1

/-- **The blocks' numbers come to 2^31 together, and to less where one is missing.** -/
theorem inc_sum {E : Type} [DecidableEq E] {S : Finset E} {f : E → Nat} (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) (h : ∀ a ∈ S, f a < 148) :
    ∑ a ∈ S, inc (f a) < 2 ^ 31 ∨ ∑ a ∈ S, inc (f a) = 2 ^ 31 ∧ ∀ c < 148, ∃ a ∈ S, f a = c := by
  have hall : ∑ c ∈ Finset.range 148, inc c = 2 ^ 31 := by decide +kernel
  rw [← Finset.sum_image (f := inc) (g := f) hf]
  have hs : S.image f ⊆ Finset.range 148 := fun c hc => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc; exact Finset.mem_range.2 (h a ha)
  by_cases hc : ∀ c < 148, ∃ a ∈ S, f a = c
  · right
    rw [Finset.Subset.antisymm hs fun c h1 => Finset.mem_image.2 (hc c (Finset.mem_range.1 h1))]
    exact ⟨hall, hc⟩
  · left
    push Not at hc
    obtain ⟨c, h1, h2⟩ := hc
    have h3 := Finset.sum_le_sum_of_subset (f := inc) (show insert c (S.image f) ⊆ Finset.range 148 from Finset.insert_subset (Finset.mem_range.2 h1) hs)
    rw [Finset.sum_insert fun h => by obtain ⟨a, ha, h4⟩ := Finset.mem_image.1 h; exact h2 a ha h4, hall] at h3
    have : 0 < inc c := by unfold inc; split <;> decide
    omega

theorem sign_int (n : Nat) : (n % 2 ^ 32 < 2 ^ 31 ∧ toInt 32 n = (n % 2 ^ 32 : Nat)) ∨ (2 ^ 31 ≤ n % 2 ^ 32 ∧ toInt 32 n = (n % 2 ^ 32 : Nat) - 4294967296) := by
  by_cases h : n % 2 ^ 32 < 2 ^ 31
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨by omega, (ite_eq_right h).trans (by norm_num)⟩
theorem sgn_gt (n : Nat) : AluOp.apply (.setp .gt 32 true) [n, 4294967295] = if n % 2 ^ 32 < 2 ^ 31 then 1 else 0 := by
  have h1 : AluOp.apply (.setp .gt 32 true) [n, 4294967295] = if decide (toInt 32 4294967295 < toInt 32 n) = true then 1 else 0 := rfl
  rw [h1, show toInt 32 4294967295 = -1 by decide]
  refine if_congr ?_ rfl rfl
  have := Nat.mod_lt n (show 0 < 2 ^ 32 by decide)
  rw [decide_eq_true_eq]
  rcases sign_int n with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h2] <;> omega
theorem sgn_lt (n : Nat) : AluOp.apply (.setp .lt 32 true) [n, 0] = if 2 ^ 31 ≤ n % 2 ^ 32 then 1 else 0 := by
  have h1 : AluOp.apply (.setp .lt 32 true) [n, 0] = if decide (toInt 32 n < toInt 32 0) = true then 1 else 0 := rfl
  rw [h1, show toInt 32 0 = 0 by decide]
  refine if_congr ?_ rfl rfl
  have := Nat.mod_lt n (show 0 < 2 ^ 32 by decide)
  rw [decide_eq_true_eq]
  rcases sign_int n with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h2] <;> omega

/-! ## The lines -/

/-- Each meeting: its word's place in the buffer, and the line of its atom; two lines on is the branch by the bit that the atom found, and three and five lines on are the polls. -/
def gates : List (Nat × Nat) := [(0, 1132), (4, 5411)]
/-- The operands of a meeting: the atom's result, the address and the number; and each poll's two registers. -/
def gateR : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (840, 103, 839, 842, 843, 844, 845, 841)
  | _ => (4932, 4930, 4931, 4934, 4935, 4936, 4937, 4933)
def gateA (o : Nat) : Term := .disp (match o with | 0 => .var 1036 | _ => .binary (.add 64) (.var 1036) (.lit 4)) 64 0
abbrev gS : Strength (Rd × Wr) := .strong (.relaxed, .release) .gpu
theorem gate_lines : ∀ g ∈ gates, line g.2 = (none, .atom gS (.sp .global) 4 (.alu (.add 32)) (gateR g.1).1 (.disp (gateR g.1).2.1 64 0) [.reg (gateR g.1).2.2.1]) ∧
    line (g.2 + 3) = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 (gateR g.1).2.2.2.1 (.disp (gateR g.1).2.1 64 0) [(.setp .lt 32 true, (gateR g.1).2.2.2.2.1, [.reg (gateR g.1).2.2.2.1, .imm 0])] (gateR g.1).2.2.2.2.1 true) ∧
    line (g.2 + 5) = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 (gateR g.1).2.2.2.2.2.1 (.disp (gateR g.1).2.1 64 0) [(.setp .gt 32 true, (gateR g.1).2.2.2.2.2.2.1, [.reg (gateR g.1).2.2.2.2.2.1, .imm 4294967295])] (gateR g.1).2.2.2.2.2.2.1 true) ∧
    line (g.2 + 2) = (some ((gateR g.1).2.2.2.2.2.2.2, true), .bra (g.2 + 5)) ∧ (gateR g.1).2.2.2.1 ≠ (gateR g.1).2.2.2.2.1 ∧ (gateR g.1).2.2.2.2.2.1 ≠ (gateR g.1).2.2.2.2.2.2.1 := by
  intro g hg
  simp only [gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel
theorem gate_terms : ∀ g ∈ gates, ((rd (bankAt g.2) (.reg (gateR g.1).2.2.1)).any fun t => sameT (strip t) (.ternary .selp (.lit 2147483501) (.lit 1) (.binary (.setp .eq 32 false) (.var 3) (.lit 0)))) = true ∧
    (∀ q ∈ [g.2, g.2 + 3, g.2 + 5], ((rd (bankAt q) (.disp (gateR g.1).2.1 64 0)).any fun t => sameT (strip t) (gateA g.1)) = true) ∧
    look (bankAt (g.2 + 2)) (gateR g.1).2.2.2.2.2.2.2 = some (.binary (.setp .gt 32 true) (.var (ans g.2 0)) (.lit 4294967295)) ∧
    headOf (g.2 + 3) ≤ g.2 ∧ headOf (g.2 + 2) ≤ g.2 ∧ (cutOf (g.2 + 5)).isSome ∧ predT (g.2 + 5) = [g.2 + 2] ∧ tryAt g.2 (.lit 0) (fun w _ l _ _ => Nat.beq (32 * w + l) (64 * g.1)) = true := by decide +kernel
theorem gate_once0 : ∀ q < len, potOk (tab [(0, 1133, 0), (5924, 5929, 0)]) [(1132, 1)] q = true := tab_ok (by decide +kernel)
theorem gate_once4 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5412, 0)]) [(5411, 1)] q = true := tab_ok (by decide +kernel)

theorem gate_num {b o : Nat} (hg : o = 0 ∨ o = 4) (h64 : b + 371311872 ≤ 2 ^ 64) {ρ : Valuation} (hb : ρ 1036 = b) : (gateA o).eval ρ = b + o := by
  rcases hg with rfl | rfl <;> simp only [gateA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, Term.eval, op_add, hb] <;> omega

namespace World
variable {o p : Nat}

theorem gate_o (hg : (o, p) ∈ gates) : (o = 0 ∧ p = 1132) ∨ (o = 4 ∧ p = 5411) := by simpa [gates] using hg

/-- The word's address, at each line. -/
theorem gate_addr (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ [p, p + 3, p + 5]) : (W.st t i).val (env k d t) (.disp (gateR o).2.1 64 0) = some (bufA k + o) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h118 : 118 ≤ W.pc t i := by
    rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact (by decide : ∀ q ∈ _, 118 ≤ q) _ hpc
  obtain ⟨-, h, -⟩ := gate_terms _ hg
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 (h _ hpc)
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]
  exact congrArg some (gate_num (by rcases gate_o hg with h | h <;> omega) (buf_room W).2.1 (buf hi.le hp h118 N.lt))
theorem gate_room (hg : (o, p) ∈ gates) (W : World k d C) : bufA k ≤ bufA k + o ∧ bufA k + o + 4 ≤ bufA k + 192314112 ∧ (bufA k + o) % 4 = 0 := by
  obtain ⟨-, -, h16⟩ := buf_room W
  rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega

/-- The atom's event. -/
abbrev gateE (k : KLaunch) (o c : Nat) (v : Val) : Ev Loc := .acc ⟨gl k (bufA k + o) 4, .rmw gS (.atom (.alu (.add 32)) [inc c] 4) (some .ret) v⟩
theorem gate_rec (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ v pk, (W.runs t)[i] = ⟨[[gateE k o t.1 v]], []⟩ ∧ ((Instr.dsts (line p).2)[0]?).bind (W.st t (i + 1)).regs = some (v.loaded 4 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hl, -⟩ := gate_lines _ hg
  simp only at hl
  obtain ⟨g1, g2, g3⟩ := gate_room hg W
  have hb := W.set.glBytes t (buf_room W).1 g1 (g2.trans (by omega)) (by decide) g3
  have ha := gate_addr hg hi hp (by rw [hpc]; simp)
  obtain ⟨h, -⟩ := gate_terms _ hg
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have hx : (W.st t i).val (env k d t) (.reg (gateR o).2.2.1) = some (inc t.1) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm by rw [show (W.st t i).pc = p from hpc]; exact h1), ← strip_eval, sameT_eq h2]
    have h3 : W.ρ t i 3 = t.1.val := by
      rw [((W.tape t).inv hi.le).2.2 3 (by decide)]
      change ((env k d t).start.regs 3).getD 0 = _
      rw [W.set.initial t]; rfl
    have hc := W.set.cta t
    simp only [Term.eval, op_sel, op_eq, h3, inc, Nat.mod_eq_of_lt (show t.1.val < 2 ^ 32 by omega), Nat.zero_mod]
    by_cases h0 : t.1.val = 0 <;> simp [h0]
  obtain ⟨told, pick, h⟩ := N.step_of ((congrArg line hpc).trans hl) hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, e1, h⟩ := h
  rw [ha] at e1; cases e1
  replace h := bind_iff.1 h; obtain ⟨l, e2, h⟩ := h
  rw [hb] at e2; cases e2
  replace h := bind_iff.1 h; obtain ⟨xs, e3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  simp only [List.mapM_cons, List.mapM_nil, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at e3
  subst e3
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨told.own 0, pick.num 0, ?_, ?_⟩
  · rw [← h5]
    have : inc t.1 % 2 ^ (8 * 4) = inc t.1 := by unfold inc; split <;> decide
    simp only [List.map_cons, List.map_nil, this]
  · rw [hl, ← h6]
    simp only [Instr.dsts, List.getElem?_cons_zero, Option.bind_some, TState.adv, TState.set, ite_true]
end World
end Lachesis.MegaMoe
