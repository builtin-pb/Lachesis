import Kernels.MegaMoeEightGpus.PoolLT
import Kernels.MegaMoeEightGpus.EpiK
import Kernels.MegaMoeEightGpus.Pull2

/-! # The epilogue's loads of a row's weight and of its origin -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem moreT_eval {ρ : Valuation} {x : Term} {c n : Nat} (hx : x.eval ρ = n) (h : n + c < 2 ^ 32) : (moreT c x).eval ρ = n + c := by
  unfold moreT
  cases hc : Nat.beq c 0 with
  | true => obtain rfl : c = 0 := Nat.eq_of_beq_eq_true hc; exact hx
  | false => simp only [Bool.cond_false, Term.eval, hx, op_add]; omega
theorem half96_eval : ∀ w < 16, 8 ≤ w → AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [w, 4294967288], 2], 96] = 96 * ((w - 8) / 4) := by decide +kernel
theorem quad_eval : ∀ w < 16, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [w, 3], 1] = 2 * (w % 4) := by decide +kernel
theorem pair_eval : ∀ l < 32, AluOp.apply (.shr 32 false) [AluOp.apply .mov [l], 4] = l / 16 := by decide +kernel
theorem in_ring : ∀ b < 640, AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3435973837], 9], 640] = 0 := by decide +kernel
theorem wtT_eval {ρ : Valuation} {w l b c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h32 : l < 32) (hb : ρ 27612 = b) (h6 : b < 640) (hc : c ≤ 64) : (wtT c).eval ρ = 192 * b + wtRow w l c := by
  unfold wtT
  rw [moreT_eval (n := 192 * b + (96 * ((w - 8) / 4) + l)) ?_ (by omega)]
  · unfold wtRow; omega
  simp only [half96T, Term.eval, hw, hl, hb]
  rw [half96_eval w h.2 h.1, in_ring b h6, op_mov, op_sub _ _ _ (by omega), op_add, op_mad]
  omega
theorem owRowT_eval {ρ : Valuation} {w l c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h32 : l < 32) (hc : c ≤ 88) : (owRowT c).eval ρ = owRow w l c := by
  unfold owRowT
  rw [moreT_eval (n := 96 * ((w - 8) / 4) + (2 * (w % 4) + l / 16)) ?_ (by omega)]
  · rfl
  simp only [half96T, Term.eval, hw, hl]
  rw [half96_eval w h.2 h.1, quad_eval w h.2, pair_eval l h32, op_add, op_add]
  omega
theorem owT_eval {ρ : Valuation} {w l b c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hl : ρ 2 = l) (h32 : l < 32) (hb : ρ 27612 = b) (h6 : b < 640) (hc : c ≤ 88) : (owT c).eval ρ = 192 * b + owRow w l c := by
  rw [owT, Term.eval, owRowT_eval hw h hl h32 hc]
  simp only [Term.eval, hb, op_mul, op_add]; unfold owRow; omega
theorem rowAtT_eval {ρ : Valuation} {x : Term} {B m n o : Nat} (hb : ρ 1036 = B) (hx : x.eval ρ = m) (hm : m < 2 ^ 20) (hn : n < 16) (h : B + 3699186432 ≤ 2 ^ 64) (ho : o < 2 ^ 31) : (rowAtT x n o).eval ρ = B + (o + n * m) := by
  have h1 : m * n < 2 ^ 24 := by have := Nat.mul_le_mul hm.le (show n ≤ 16 by omega); have := Nat.mul_lt_mul_of_lt_of_le hm (show n ≤ 16 by omega) (by decide); omega
  rw [rowAtT, disp_eval]
  simp only [Term.eval, hb, hx, op_mov, op_add, op_wide32]
  rw [Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mul_comm n m]
  omega

/-- A lane with no task has left. -/
theorem there_kind : domOk 3465 [(3466, 5763), (6492, 6502)] = true ∧ headOf 3465 ≤ 3441 ∧ line 3441 = (some (2744, true), .bra 5767) ∧ look (bankAt 3441) 2744 = some (.binary (.setp .eq 32 false) (.var 27604) (.lit 0)) := by decide +kernel

namespace World
/-- Where a line of the table is, the task is not the shared expert's. -/
theorem low_kind {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : lowKind (W.pc t i) = true) : W.ρ t i 27604 % 2 ^ 32 < 3 := by
  unfold lowKind at h
  generalize hpc : W.pc t i = p at h
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have h3 : p < 6503 := h3
  have hlen : p < len := by unfold len; omega
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨g1, g2⟩ := at_head W hi.le hpc hlen rfl h2
    split at h
    swap
    · cases h
    rename_i b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h, h4⟩, h5⟩ := h
    split at h
    swap
    · cases h
    rename_i r q hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨⟨h6, h7⟩, h8⟩ := h
    subst h6
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h8
    rw [sameT_eq h10] at h9
    generalize hj : i - (p - headOf p) = j at g1 g2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => rcases (W.way t).code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1' := (W.way t).pc0; rw [h0] at h1'; rw [show (W.st t 0).pc = headOf p from g1] at h1'; omega)
      | succ m => exact ⟨m, rfl⟩
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml g1 (by omega) (by omega) h4
    rw [hb, List.mem_singleton] at hpr
    have hc := (took_br hml hpr hl h9).1 (by rw [g1]; intro h; rw [h] at h7; simp at h7)
    rw [Term.eval, op_lt] at hc
    have hc := ite10 hc
    rw [g2 27604 (.inr (by unfold ans; omega)), keep_ans W hml (by decide) (.inl (by rw [hpr]; unfold ans; omega))]
    simpa [Term.eval] using hc
  · obtain ⟨j, h4, h5⟩ := List.any_eq_true.1 h
    rw [List.mem_range] at h4
    split at h5
    swap
    · cases h5
    rename_i r u hl
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h5
    rw [sameT_eq h10] at h9
    have hc := (W.way t).passed1 (i := i) (p := p) hi.le hpc hlen (Nat.le_add_right _ _) (by omega) hl h9 (by
      have : 27604 < ans (headOf p + j) 0 := by unfold ans; omega
      simp [Term.avoids, blt_dec, this])
    rw [Term.eval, op_gt] at hc
    have hc := ite01 hc
    simp only [Term.eval] at hc
    omega

/-- **Which row a lane of the epilogue takes the weight of**: it is in a task of kind 1. -/
theorem weight_at (TN : ToldAll W) {t : Thread k} {i c : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : (W.pc t i, c) ∈ wtLd) :
    8 ≤ wp t ∧ ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 1 ∧ W.Posted t.1 n 4 (W.ρ t i 27612) ∧ W.ρ t i 27612 < 640 ∧ ∃ d a, line (W.pc t i) = (none, .ld .weak (.sp .global) 4 [d] a) ∧ (W.st t i).val (env k t) a = some (C.buffer k.r k.r + (1492753152 + 4 * (192 * W.ρ t i 27612 + wtRow (wp t) (ln t) c))) := by
  have h1 := List.all_eq_true.1 ld_paths.1 _ h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
  have hw : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (.inl (by omega)), W.wp_lt t⟩
  obtain ⟨n, a1, a2, a3, a4, a5⟩ := Epi.first_task TN hi hp hw (by simp only [Epi.path1, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h1)
  have hk := low_kind hi (List.all_eq_true.1 low_kinds _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)))
  have h9 : W.ρ t i 27604 = 1 := by rcases a3 with h | ⟨h, -⟩ <;> [exact h; (rw [h] at hk; exact absurd hk (by decide))]
  refine ⟨hw.1, n, a1, by rw [← h9]; exact a2.1, a2.2.1, a5, ?_⟩
  have g := List.all_eq_true.1 wt_lines _ h
  simp only [rowLdOk] at g
  split at g
  swap
  · cases g
  rename_i w d a hl
  rw [Bool.and_eq_true, Nat.beq_eq] at g
  obtain ⟨rfl, g⟩ := g
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 g
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hc : c ≤ 64 := (by decide : ∀ x ∈ wtLd, x.2 ≤ 64) _ h
  have hln := ln_lt t
  refine ⟨d, a, hl, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 g1, sameT_eq g2]
  exact congrArg some (rowAtT_eval (o := 1492753152) (buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)) (wtT_eval (who_num hi.le hp (by omega)).2 hw (ln_num hi.le) hln rfl a5 hc) (by unfold wtRow; omega) (by decide) (buf_room W W.set.gpu).2.1 (by decide))
/-- **Which row's origin it takes**: it is in a task of kind 2. -/
theorem origin_at (TN : ToldAll W) {t : Thread k} {i c w : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : (W.pc t i, c, w) ∈ owLd) :
    8 ≤ wp t ∧ w < 3 ∧ ∃ n s, W.rnd t i = n + 1 ∧ W.Tasked t.1 n 2 (W.ρ t i 27612) s ∧ W.ρ t i 27612 < 640 ∧ ∃ d a, line (W.pc t i) = (none, .ld .weak (.sp .global) 4 [d] a) ∧ (W.st t i).val (env k t) a = some (C.buffer k.r k.r + (155357952 + 12 * (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) + 4 * w)) := by
  have h1 := List.all_eq_true.1 ld_paths.2 _ h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
  have hw : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (.inl (by omega)), W.wp_lt t⟩
  obtain ⟨n, a1, a2, a3, -, a4⟩ := epi_task hi hp (.inl (by omega))
  obtain ⟨u, iu, a5⟩ := id a2
  have a6 := (told_low a5).1 rfl
  obtain ⟨u0, iu0, b1, -, b2⟩ := Epi.kind_of hi hp hw (.inr (by simp only [Epi.path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega))
  have b2 := b2 (by simp only [Epi.path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  have hk := low_kind hi (List.all_eq_true.1 low_kinds _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)))
  have h0 : W.ρ t i 27604 ≠ 0 := by
    have T := W.way t
    obtain ⟨d1, d2, d3, d4⟩ := there_kind
    have wi : ∀ {q : Nat}, within [(3466, 5763), (6492, 6502)] q = true ↔ 3466 ≤ q ∧ q < 5763 ∨ 6492 ≤ q ∧ q < 6502 := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
    obtain ⟨j, hj, hjp, hin⟩ := T.since_dom d1 hi.le (wi.2 (show 3466 ≤ W.pc t i ∧ W.pc t i < 5763 ∨ _ by omega)) (show W.pc t i < tlen by unfold tlen; omega)
    have hjp : W.pc t j = 3465 := hjp
    have hc := passed_br (W := W) (i := j) (by omega) hjp (by decide) d2 (by decide) d3 d4 (by decide) (by decide)
    rw [Term.eval, op_eq] at hc
    have e5 : W.ρ t i 27604 = W.ρ t j 27604 := T.hold_ans (K := 3438) (k := 0) (by decide) (by decide) hj.le hi.le fun m h5 h6 h7 => by
      have h7 : W.pc t m = 3438 := h7
      rcases Nat.eq_or_lt_of_le h5 with rfl | h8
      · omega
      · have := wi.1 (hin m h8 h6.le); change 3466 ≤ W.pc t m ∧ _ ∨ 6492 ≤ W.pc t m ∧ _ at this; omega
    rw [e5]; intro h; exact ite01 hc (by simp only [Term.eval, h])
  have h9 : W.ρ t i 27604 = 2 := by rcases Epi.second_kind _ (by omega) h0 b2 with h | h <;> [exact h; (rw [h] at hk; exact absurd hk (by decide))]
  have a7 : W.ρ t i 27612 < 640 := by have := Epi.tile_lt TN hi hp; omega
  have hcw : c ≤ 88 ∧ w < 3 := (by decide : ∀ x ∈ owLd, x.2.1 ≤ 88 ∧ x.2.2 < 3) _ h
  refine ⟨hw.1, hcw.2, n, _, a1, ⟨by rw [← h9]; exact a2, a3, a4⟩, a7, ?_⟩
  have g := List.all_eq_true.1 ow_lines _ h
  simp only [rowLdOk] at g
  split at g
  swap
  · cases g
  rename_i w' d a hl
  rw [Bool.and_eq_true, Nat.beq_eq] at g
  obtain ⟨rfl, g⟩ := g
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 g
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hln := ln_lt t
  refine ⟨d, a, hl, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 g1, sameT_eq g2]
  exact congrArg some ((rowAtT_eval (o := 155357952 + 4 * w) (buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)) (owT_eval (who_num hi.le hp (by omega)).2 hw (ln_num hi.le) hln rfl a7 hcw.1) (by unfold owRow; omega) (by decide) (buf_room W W.set.gpu).2.1 (by omega)).trans (by omega))
end World
end Lachesis.MegaMoeEightGpus
