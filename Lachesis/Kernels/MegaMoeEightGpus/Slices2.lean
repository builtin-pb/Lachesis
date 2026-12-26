import Kernels.MegaMoeEightGpus.SlicesM

/-! # The marks on a tile's slices: who makes them -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The mark of a slice, by one of the pair's blocks. -/
def oneMarkT : Term := .binary (.shl 64) (.lit 1) (.binary (.or 32) (.binary (.shl 32) (.var 27676) (.lit 1)) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0))))
/-- What is left of a tile's number by the ring's 640. -/
def tile640 (v : Nat) : Term := .binary (.sub 32) (.var v) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 3435973837)) (.lit 9)) (.lit 640))
def markA (v : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (tile640 v) (.lit 4))) (.binary (.mulWide 32 false) (tile640 v) (.lit 4))) (.lit 8426240)) 64 0
def countA (v : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var v) (.lit 4))) (.lit 21009152)) 64 0
theorem line5183 : line 5183 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 8 1 (.alu (.xor 64)) (.disp 4603 64 0) [.reg 4605]) ∧ (rd (bankAt 5183) (.disp 4603 64 0)).any (fun t => sameT (strip t) (strip (markA 27612))) = true ∧ rd (bankAt 5183) (.reg 4605) = some oneMarkT := by decide +kernel
theorem line5176 : line 5176 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 4599 64 0) [.reg 4600]) ∧ (rd (bankAt 5176) (.disp 4599 64 0)).any (fun t => sameT (strip t) (strip (countA 27612))) = true ∧ rd (bankAt 5176) (.reg 4600) = some (.lit 1) := by decide +kernel
theorem oneMark_num : ∀ s < 28, ∀ r < 2, AluOp.apply (.shl 64) [1, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [s, 1], AluOp.apply .selp [1, 0, AluOp.apply (.setp .ne 32 false) [r, 0]]]] = 2 ^ (2 * s + r) := by decide +kernel
theorem mark_eval {ρ : Valuation} {s r : Nat} (hs : ρ 27676 = s) (hr : ρ 0 = r) (h1 : s < 28) (h2 : r < 2) : oneMarkT.eval ρ = 2 ^ (2 * s + r) := by
  simp only [oneMarkT, Term.eval, hs, hr, op_mov]; exact oneMark_num s h1 r h2
theorem over640 : ∀ b < 640, AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3435973837], 9] = 0 := by decide +kernel
theorem tile640_eval {ρ : Valuation} {v b : Nat} (hv : ρ v = b) (hb : b < 640) : (tile640 v).eval ρ = b := by
  have e1 := over640 b hb
  simp only [tile640, Term.eval, hv]
  rw [e1, op_mul, op_sub _ _ _ (by omega)]; omega
theorem markA_eval {ρ : Valuation} {v b B : Nat} (hv : ρ v = b) (hb : b < 640) (hB : ρ 1036 = B) (h : B + 3699186432 ≤ 2 ^ 64) : (markA v).eval ρ = B + (8426240 + 8 * b) := by
  rw [markA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, tile640_eval hv hb, hB, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]; omega
theorem countA_eval {ρ : Valuation} {v b B : Nat} (hv : ρ v = b) (hb : b < 640) (hB : ρ 1036 = B) (h : B + 3699186432 ≤ 2 ^ 64) : (countA v).eval ρ = B + (21009152 + 4 * b) := by
  rw [countA, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, hv, hB, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]; omega
/-- The ways to the two lines, by the task's kind. -/
theorem kind_split : line 3477 = (some (2775, true), .bra 5189) ∧ look (bankAt 3477) 2775 = some (.binary (.setp .ne 32 false) (.binary (.and 32) (.var 27604) (.lit 4294967293)) (.lit 1)) ∧ domOk 3477 [(3478, 5189), (6492, 6497)] = true ∧
    line 5171 = (some (4596, true), .bra 5178) ∧ look (bankAt 5171) 4596 = some (.binary (.setp .lt 32 false) (.var 27604) (.lit 3)) ∧ predT 5178 = [5171] ∧ headOf 5183 = 5178 ∧ headOf 5176 ≤ 5171 ∧ (cutOf 5178).isSome := by decide +kernel

namespace World
/-- The tiles of tasks are some of the ring's. -/
theorem tile_low (S : Sums W) {c n kd b s : Nat} (h : W.Tasked c n kd b s) (hk : kd ≠ 0) : b < 640 := by
  have h1 := Arith.off_le (rows_small W.set)
  have h2 := W.set.rows_le
  rcases job_is S h hk with ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
  · unfold blocksTo at h3; omega
  · unfold blocksTo at h3; omega
  · unfold Arith.blk at h3; omega
  · unfold Arith.blk at h3; omega
/-- The kind at the two lines that count. -/
theorem kinds_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5183 ∨ W.pc t i = 5176) : (W.pc t i = 5183 → W.ρ t i 27604 = 1) ∧ (W.pc t i = 5176 → W.ρ t i 27604 = 3) := by
  have T := W.way t
  obtain ⟨b1, b2, b3, c1, c2, c3, c4, c5, c6⟩ := kind_split
  obtain ⟨n, -, ⟨u, iu, g⟩, -⟩ := epi_task hi hp (by omega)
  have h4 := (told_low g).1 rfl
  have win : ∀ {q : Nat}, within [(3478, 5189), (6492, 6497)] q = true ↔ 3478 ≤ q ∧ q < 5189 ∨ 6492 ≤ q ∧ q < 6497 := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  -- the first product
  obtain ⟨m, g1, g2, g3⟩ := T.since_dom b3 hi.le (win.2 (show 3478 ≤ W.pc t i ∧ W.pc t i < 5189 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6497 by omega)) (show W.pc t i < tlen by unfold tlen; omega)
  have g2 : W.pc t m = 3477 := g2
  have g4 := win.1 (g3 (m + 1) (by omega) (by omega))
  have hc := (took_br (by omega) g2 b1 b2).2 fun h => by have : W.pc t (m + 1) = 5189 := h; have g4 : 3478 ≤ W.pc t (m + 1) ∧ W.pc t (m + 1) < 5189 ∨ 6492 ≤ W.pc t (m + 1) ∧ W.pc t (m + 1) < 6497 := g4; omega
  have e1 : W.ρ t i 27604 = W.ρ t m 27604 := T.hold_ans (K := 3438) (k := 0) (by decide) (by decide) g1.le hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · have := win.1 (g3 q h1 h2.le); omega
    · subst h1; rw [show (W.st t m).pc = 3477 from g2] at h3; cases h3
  simp only [Term.eval, op_ne, op_and, ← e1] at hc
  have h13 : W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 3 := by
    generalize W.ρ t i 27604 = z at *
    interval_cases z <;> first | exact .inl rfl | exact .inr rfl | exact absurd hc (by decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g1, g⟩ := at_head W hi.le h (by decide) c4 (by decide)
    obtain ⟨m, hm⟩ : ∃ m, i - (5183 - 5178) = m + 1 := ⟨i - 6, by
      have : i - (5183 - 5178) ≠ 0 := fun h0 => by rw [h0] at g1; exact absurd (T.pc0.symm.trans g1) (by rcases T.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide)
      omega⟩
    rw [hm] at g1 g
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml g1 (by decide) (by decide) c6
    rw [c3, List.mem_singleton] at hpr
    have hc := (took_br hml hpr c1 c2).1 (by rw [g1]; decide)
    have e2 : W.ρ t i 27604 = W.ρ t m 27604 := (g 27604 (.inr (by decide))).trans (keep_ans W hml (by decide) (.inl (by rw [hpr]; decide)))
    simp only [Term.eval, op_lt, ← e2] at hc
    rcases h13 with h | h
    · exact h
    · rw [h] at hc; exact absurd (by decide) hc
  · have hc := T.passed1 (i := i) (p := 5176) (q := 5171) (r := 4596) (u := 5178) hi.le h (by decide) c5 (by decide) c1 c2 (by decide)
    simp only [Term.eval, op_lt] at hc
    rcases h13 with h | h
    · rw [h] at hc; exact absurd hc (by decide)
    · exact h

/-- A mark on tile `b`'s word, made at record `m` of thread `u`: the bit of slice `s`. -/
def MarkAt (W : World k C) (b s : Nat) (w : W.E) (u : Thread k) (m : Nat) : Prop := W.pc u m = 5183 ∧ wp u = 8 ∧ s < 28 ∧ (∃ n, W.rnd u m = n + 1 ∧ W.Tasked u.1 n 1 b s) ∧
  ∃ v, W.H.ev w = .own u (u, m) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (8426240 + 8 * b) 8, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [2 ^ (2 * s + rk u)] 8) none v⟩)
/-- A slice of the shared expert's tile `b` counted, at record `m` of thread `u`. -/
def CountAt (W : World k C) (b s : Nat) (w : W.E) (u : Thread k) (m : Nat) : Prop := W.pc u m = 5176 ∧ wp u = 8 ∧ s < 24 ∧ (∃ n, W.rnd u m = n + 1 ∧ W.Tasked u.1 n 3 b s) ∧
  ∃ v, W.H.ev w = .own u (u, m) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (21009152 + 4 * b) 4, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩)

theorem mark_role : (∀ w < 16, ∀ r < 2, (roleAt 5183).testBit (2 * w + r) = true → w = 8) ∧ ∀ w < 16, ∀ r < 2, (roleAt 5176).testBit (2 * w + r) = true → w = 8 := by decide +kernel
/-- **A mark as an event, with its task.** -/
theorem mark_is (S : Sums W) {u : Thread k} {m j : Nat} {w : W.E} {x : Access Loc Empty .thread} (h : W.H.ev w = .own u (u, m) j (.acc x)) (hpc : W.pc u m = 5183) : ∃ b s, b < 640 ∧ W.MarkAt b s w u m := by
  have hi := ev_len h
  have hp := past_of h
  obtain ⟨n, h1, h2, h3, -, h4⟩ := epi_task hi hp (by omega)
  rw [(kinds_at hi hp (.inl hpc)).1 hpc] at h2
  have hT : W.Tasked u.1 n 1 (W.ρ u m 27612) (W.ρ u m 27676) := ⟨h2, h3, h4⟩
  have hb := tile_low S hT (by decide)
  have hs : W.ρ u m 27676 < 28 := by rcases tasked_low hT with h | h | h | h | h <;> omega
  have hw : wp u = 8 := mark_role.1 _ (W.wp_lt u) _ (rk_lt u) (by have := role hi hp (by omega); rwa [hpc] at this)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hB := buf_at hi.le hp (by omega) (show W.pc u m < tlen by unfold tlen; omega)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line5183.2.1
  have ha : (W.st u m).val (env k u) (.disp 4603 64 0) = some (C.buffer k.r k.r + (8426240 + 8 * W.ρ u m 27612)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 4603 64 0) (by rw [show (W.st u m).pc = 5183 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, markA_eval rfl hb hB (buf_room W W.set.gpu).2.1]
  have hx : (W.st u m).val (env k u) (.reg 4605) = some (2 ^ (2 * W.ρ u m 27676 + rk u)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .reg 4605) (by rw [show (W.st u m).pc = 5183 from hpc]; exact line5183.2.2), mark_eval rfl (show W.ρ u m 0 = rk u from (fit hi.le hp (by omega)).1.base 0 rfl) hs (rk_lt u)]
  obtain ⟨v, hrec⟩ := N.rec_red1 ((congrArg line hpc).trans line5183.1) (by decide) ha (in_buffer W u (by unfold At.size; omega) (by decide) (by decide) (by omega)) hx
  obtain ⟨rfl, rfl⟩ := sole_acc h (List.getElem?_eq_getElem hi) hrec
  have hlt : 2 ^ (2 * W.ρ u m 27676 + rk u) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by have := rk_lt u; omega)
  rw [Nat.mod_eq_of_lt hlt] at h
  exact ⟨_, _, hb, hpc, hw, hs, ⟨n, h1, hT⟩, v, h⟩
theorem count_is (S : Sums W) {u : Thread k} {m j : Nat} {w : W.E} {x : Access Loc Empty .thread} (h : W.H.ev w = .own u (u, m) j (.acc x)) (hpc : W.pc u m = 5176) : ∃ b s, b < 640 ∧ W.CountAt b s w u m := by
  have hi := ev_len h
  have hp := past_of h
  obtain ⟨n, h1, h2, h3, -, h4⟩ := epi_task hi hp (by omega)
  rw [(kinds_at hi hp (.inr hpc)).2 hpc] at h2
  have hT : W.Tasked u.1 n 3 (W.ρ u m 27612) (W.ρ u m 27676) := ⟨h2, h3, h4⟩
  have hb := tile_low S hT (by decide)
  have hs : W.ρ u m 27676 < 24 := by rcases tasked_low hT with h | h | h | h | h <;> omega
  have hw : wp u = 8 := mark_role.2 _ (W.wp_lt u) _ (rk_lt u) (by have := role hi hp (by omega); rwa [hpc] at this)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hB := buf_at hi.le hp (by omega) (show W.pc u m < tlen by unfold tlen; omega)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line5176.2.1
  have ha : (W.st u m).val (env k u) (.disp 4599 64 0) = some (C.buffer k.r k.r + (21009152 + 4 * W.ρ u m 27612)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (a := .disp 4599 64 0) (by rw [show (W.st u m).pc = 5176 from hpc]; exact h5), ← strip_eval, sameT_eq h6, strip_eval, countA_eval rfl hb hB (buf_room W W.set.gpu).2.1]
  obtain ⟨v, hrec⟩ := N.rec_red1 ((congrArg line hpc).trans line5176.1) (by decide) ha (in_buffer W u (by unfold At.size; omega) (by decide) (by decide) (by omega)) (rd_ok N.win N.lt32 N.on.2 (a := .reg 4600) (by rw [show (W.st u m).pc = 5176 from hpc]; exact line5176.2.2))
  obtain ⟨rfl, rfl⟩ := sole_acc h (List.getElem?_eq_getElem hi) hrec
  exact ⟨_, _, hb, hpc, hw, hs, ⟨n, h1, hT⟩, v, h⟩
end World
end Lachesis.MegaMoeEightGpus
