import Kernels.MegaMoeEightGpus.FarewellPoll
import Kernels.MegaMoeEightGpus.PutA
import Kernels.MegaMoeEightGpus.FarewellOpen

/-! # The blocks' two meetings: a word that 148 atoms turn

Lane 0 of a block's warp 0, and lane 0 of its warp 8, adds to a word: 2^31 - 147 in block 0 and 1 in every other. So bit 31 turns with the last of the 148 atoms, whichever it is, and whoever has seen it turn has heard them all. Here are the lines and their records. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What a block adds. -/
def inc (c : Nat) : Nat := if c = 0 then 2147483501 else 1
theorem inc_lt (c : Nat) : inc c < 2 ^ 32 := by unfold inc; split <;> decide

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

/-! ## The lines -/

/-- Each meeting: its word's place in the buffer, and the line of its atom; the next line polls until the top bit is not as the atom has found it. -/
def gates : List (Nat × Nat) := [(0, 1049), (4, 5783)]
/-- The operands of a meeting: the atom's result, the address and the number; the poll's three registers. -/
def gateR : Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (780, 103, 779, 781, 782, 783)
  | _ => (5140, 5138, 5139, 5141, 5142, 5143)
def gateA (o : Nat) : Term := .disp (match o with | 0 => .var 1036 | _ => .binary (.add 64) (.var 1036) (.lit 4)) 64 0
abbrev gS : Strength (Rd × Wr) := .strong (.relaxed, .release) .gpu
theorem gate_lines : ∀ g ∈ gates, line g.2 = (none, .atom gS (.sp .global) 4 (.alu (.add 32)) (gateR g.1).1 (.disp (gateR g.1).2.1 64 0) [.reg (gateR g.1).2.2.1]) ∧
    line (g.2 + 1) = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 (gateR g.1).2.2.2.1 (.disp (gateR g.1).2.1 64 0) [(.xor 32, (gateR g.1).2.2.2.2.1, [.reg (gateR g.1).2.2.2.1, .reg (gateR g.1).1]), (.setp .gt 32 true, (gateR g.1).2.2.2.2.2, [.reg (gateR g.1).2.2.2.2.1, .imm 4294967295])] (gateR g.1).2.2.2.2.2 true) ∧
    (gateR g.1).1 ≠ (gateR g.1).2.2.2.1 ∧ (gateR g.1).2.2.2.2.1 ≠ (gateR g.1).2.2.2.1 ∧ (gateR g.1).2.2.2.2.2 ≠ (gateR g.1).2.2.2.1 := by
  intro g hg
  simp only [gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel
theorem gate_terms : ∀ g ∈ gates, ((rd (bankAt g.2) (.reg (gateR g.1).2.2.1)).any fun t => sameT (strip t) (.ternary .selp (.lit 2147483501) (.lit 1) (.binary (.setp .eq 32 false) (.var 3) (.lit 0)))) = true ∧
    (∀ q ∈ [g.2, g.2 + 1], ((rd (bankAt q) (.disp (gateR g.1).2.1 64 0)).any fun t => sameT (strip t) (gateA g.1)) = true) ∧
    rd (bankAt (g.2 + 1)) (.reg (gateR g.1).1) = some (.var (ans g.2 0)) ∧ headOf (g.2 + 1) ≤ g.2 ∧ tryAt g.2 (.lit 0) (fun w _ l _ _ => Nat.beq (32 * w + l) (64 * g.1)) = true := by decide +kernel
theorem gate_once0 : ∀ q < tlen, potOk (tab [(0, 1050, 0), (6487, 6492, 0)]) [(1049, 1)] q = true := tab_ok (by decide +kernel)
theorem gate_once4 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5784, 0), (6492, 6502, 0)]) [(5783, 1)] q = true := tab_ok (by decide +kernel)

theorem gate_num {b o : Nat} (hg : o = 0 ∨ o = 4) (h64 : b + At.size ≤ 2 ^ 64) {ρ : Valuation} (hb : ρ 1036 = b) : (gateA o).eval ρ = b + o := by
  unfold At.size at h64
  rcases hg with rfl | rfl <;> simp only [gateA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, Term.eval, op_add, hb] <;> omega

namespace World
variable {o p : Nat}

theorem gate_o (hg : (o, p) ∈ gates) : (o = 0 ∧ p = 1049) ∨ (o = 4 ∧ p = 5783) := by simpa [gates] using hg

/-- Whoever has issued an event has a record there. -/
theorem in_run {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h
  cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- The word's address, at each line. -/
theorem gate_addr (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ [p, p + 1]) : (W.st t i).val (env k t) (.disp (gateR o).2.1 64 0) = some (C.buffer k.r k.r + o) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h118 : 118 ≤ W.pc t i ∧ W.pc t i < tlen := by
    rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact (by decide : ∀ q ∈ _, 118 ≤ q ∧ q < tlen) _ hpc
  obtain ⟨-, h, -⟩ := gate_terms _ hg
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 (h _ hpc)
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]
  exact congrArg some (gate_num (by rcases gate_o hg with h | h <;> omega) (W.set.buf_low W.set.gpu).1 (buf_at hi.le hp h118.1 h118.2))
theorem gate_bytes (W : World k C) (hg : (o, p) ∈ gates) (t : Thread k) : (env k t).bytes (.sp .global) 4 4 (C.buffer k.r k.r + o) = some (bytesOf k k.r o 4) :=
  W.set.bytes_buf t W.set.gpu (by unfold At.size; rcases gate_o hg with h | h <;> omega) (by decide) (by decide) (by rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)

/-- The atom's event, and the polls'. -/
abbrev gateE (k : Job) (o c : Nat) (v : Val) : Ev Loc := .acc ⟨bytesOf k k.r o 4, .rmw gS (.atom (.alu (.add 32)) [inc c] 4) (some .ret) v⟩
abbrev pollE (k : Job) (o : Nat) (u : Use .thread) (v : Val) : Ev Loc := .acc ⟨bytesOf k k.r o 4, .read (.strong .acquire .gpu) u v⟩

theorem gate_rec (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ v pk, (W.runs t)[i] = ⟨[[gateE k o t.1 v]], []⟩ ∧ (W.st t (i + 1)).regs (gateR o).1 = some (v.loaded 4 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have ha := gate_addr hg hi hp (by rw [hpc]; simp)
  obtain ⟨h, -⟩ := gate_terms _ hg
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have hx : (W.st t i).val (env k t) (.reg (gateR o).2.2.1) = some (inc t.1) := by
    rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm by rw [show (W.st t i).pc = p from hpc]; exact h1), ← strip_eval, sameT_eq h2]
    have hc := W.set.cta t
    simp only [Term.eval, op_sel, op_eq, (tid_num hi.le).2, inc, Nat.mod_eq_of_lt (show t.1.val < 2 ^ 32 by omega), Nat.zero_mod]
    by_cases h0 : t.1.val = 0 <;> simp [h0]
  obtain ⟨v, pk, h3, h4⟩ := N.rec_atom ((congrArg line hpc).trans (gate_lines _ hg).1) ha (gate_bytes W hg t) (xs := [inc t.1]) (by simp [hx]) rfl
  refine ⟨v, pk, ?_, h4⟩
  rw [h3, List.map_singleton, Nat.mod_eq_of_lt (inc_lt t.1)]

/-- What a poll records: it ends on the numbers whose top bit is not as the atom has found it. -/
theorem gate_poll (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p + 1) :
    ∃ (c : Cond) (u0 u1 : Val), (W.runs t)[i] = ⟨[[pollE k o (.test c) u0], [pollE k o (.wait c) u1]], []⟩ ∧ (∃ b q, c = .exits b q true) ∧ ∀ z, c.eval (.num z) = some (decide (¬(2 ^ 31 ≤ z % 2 ^ 32 ↔ 2 ^ 31 ≤ W.ρ t i (ans p 0) % 2 ^ 32))) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨-, hl, n1, n2, n3⟩ := gate_lines _ hg
  obtain ⟨-, -, hr, -⟩ := gate_terms _ hg
  simp only at hl n1 n2 n3 hr
  have hl' := (congrArg line hpc).trans hl
  have ha := gate_addr hg hi hp (by rw [hpc]; simp)
  have hb := gate_bytes W hg t
  have hv := spin_valid hi hp (by rcases gate_o hg with ⟨-, h⟩ | ⟨-, h⟩ <;> omega) hl' W.set.gpu (by decide) (by decide) (by unfold At.size; rcases gate_o hg with h | h <;> omega) (by rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl) ha
  have h1 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) (.reg (gateR o).1) = some (.var (ans p 0)) by rw [show (W.st t i).pc = p + 1 from hpc]; exact hr)
  have hS := iter_two (e := env k t) (s := W.st t i) (u := (gateR o).2.2.2.1) (y := (gateR o).2.2.2.2.1) (x := (gateR o).2.2.2.2.2) (m := 4294967295) (n := W.ρ t i (ans p 0)) (b := .reg (gateR o).1) (o := .xor 32) (c := .gt) (w := 32) (sg := true) rfl (fun _ => rfl)
    (fun z => by change (if (gateR o).1 = (gateR o).2.2.2.1 then some z else (W.st t i).regs (gateR o).1) = _; rw [ite_eq_right n1]; exact h1) ⟨n2, n3⟩
  obtain ⟨c, u0, u1, -, h2, h3, h4, -⟩ := N.rec_spin hl' hv ha hb (by simp) hS (fun z => by change (if _ = _ then some _ else _) = _; rw [ite_eq_left rfl])
  refine ⟨c, u0, u1, h2, h4, fun z => ?_⟩
  rw [h3, sgn_gt]
  have := xor_bit z (W.ρ t i (ans p 0))
  by_cases h5 : AluOp.apply (.xor 32) [z, W.ρ t i (ans p 0)] % 2 ^ 32 < 2 ^ 31
  · rw [ite_eq_left h5]; exact congrArg some (decide_eq_false (not_not.2 (this.1 h5))).symm
  · rw [ite_eq_right h5]; exact congrArg some (Eq.symm (show decide _ = true by rw [decide_eq_true_eq]; exact fun h => h5 (this.2 h)))

/-- An event of a record of one. -/
theorem sole_ev {e : W.E} {t : Thread k} {i j : Nat} {x y : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (hi : i < (W.runs t).length) (hr : (W.runs t)[i] = ⟨[[y]], []⟩) : j = 0 ∧ x = y := by
  obtain ⟨i', n, rc, e1, h1, h2⟩ := own_pos h
  cases e1
  rw [List.getElem?_eq_getElem hi, hr] at h1; cases h1
  cases j with
  | succ j => simp at h2
  | zero => cases n with
    | succ n => simp at h2
    | zero => simp at h2; exact ⟨rfl, h2.symm⟩
/-- An event of a record of two, one after the other. -/
theorem duo_ev {e : W.E} {t : Thread k} {i j : Nat} {x y z : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (hi : i < (W.runs t).length) (hr : (W.runs t)[i] = ⟨[[y], [z]], []⟩) : j = 0 ∧ x = y ∨ j = 1 ∧ x = z := by
  obtain ⟨i', n, rc, e1, h1, h2⟩ := own_pos h
  cases e1
  rw [List.getElem?_eq_getElem hi, hr] at h1; cases h1
  cases n with
  | succ n => rcases j with _ | _ | j <;> simp at h2
  | zero => rcases j with _ | _ | j <;> simp at h2 <;> [exact .inl ⟨rfl, h2.symm⟩; exact .inr ⟨rfl, h2.symm⟩]

theorem gate_in (b : Nat) (hb : b < 4) : buf k (o + b) ∈ wordAt k.r o 4 := mem_word.2 ⟨b, hb, rfl⟩

/-- **Whatever the launch writes in the word is a block's atom.** -/
theorem gate_writer (hg : (o, p) ∈ gates) {e : W.E} (hm : W.Mine e) (hw : W.H.Writes e) {b : Nat} (hb : b < 4) (hin : W.H.In e (buf k (o + b))) :
    ∃ (t : Thread k) (i : Nat) (v : Val), W.H.ev e = .own t (t, i) 0 (gateE k o t.1 v) ∧ W.pc t i = p ∧ i < (W.runs t).length ∧ W.Past t i := by
  have ho := gate_o hg
  obtain ⟨t, i, j, a, hev, y, hy, v, j', -, -, -, x, hx, h1, h2, h3⟩ := write_head hm hw W.set.gpu hin (by omega)
  have hi := in_run hev
  have hp := past_of hev
  have hpc : W.pc t i = p ∨ W.pc t i = p + 1 := by
    have key : ∀ x ∈ headT, x.2.1 < 8 → x = (1049, 0, 4) ∨ x = (1050, 0, 4) ∨ x = (5783, 4, 8) ∨ x = (5784, 4, 8) := by decide
    rw [← h1]
    rcases key x hx (by omega) with rfl | rfl | rfl | rfl <;> simp only at h2 h3 ⊢ <;> omega
  rcases hpc with hpc | hpc
  · obtain ⟨u, -, hr, -⟩ := gate_rec hg hi hp hpc
    obtain ⟨rfl, h4⟩ := sole_ev hev hi hr
    exact ⟨t, i, u, by rw [hev, h4], hpc, hi, hp⟩
  · obtain ⟨c, u0, u1, hr, -⟩ := gate_poll hg hi hp hpc
    exfalso
    rcases duo_ev hev hi hr with ⟨-, h4⟩ | ⟨-, h4⟩ <;> rw [h4] at hev <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at hw

theorem gate_who (hg : (o, p) ∈ gates) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : wp t = 2 * o ∧ ln t = 0 := by
  obtain ⟨-, -, -, -, h⟩ := gate_terms _ hg
  obtain ⟨σ, h1, -⟩ := tried hi hp (by rcases gate_o hg with h | h <;> omega) (hpc ▸ h)
  rw [Nat.beq_eq] at h1
  have := ln_lt t
  rcases gate_o hg with h | h <;> obtain ⟨rfl, -⟩ := h <;> simp only at h1 <;> omega
theorem gate_once (hg : (o, p) ∈ gates) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : W.pc t i = p) (h' : W.pc t j = p) : i = j := by
  have key : ∀ {m}, m < (W.runs t).length → W.pc t m = p → cnt (W.st t) p m = 0 := fun {m} hm h => by
    rcases gate_o hg with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := (W.way t).pot gate_once0 hm.le (a := 0) (by rw [show (W.st t m).pc = _ from h]; decide) (by rw [show (W.st t m).pc = _ from h]; rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    · have := (W.way t).pot gate_once4 hm.le (a := 0) (by rw [show (W.st t m).pc = _ from h]; decide) (by rw [show (W.st t m).pc = _ from h]; rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  exact (W.way t).visit_eq h h' ((key hi h).trans (key hj h').symm)
end World
end Lachesis.MegaMoeEightGpus
