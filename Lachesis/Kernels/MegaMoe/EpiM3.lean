import Kernels.MegaMoe.EpiM2

/-! # Where the epilogue stores the results of the second matrix -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- The stores of results: the line, the branch by which a lane without a row leaves, the head behind the load of the row's origin, the number that is the origin, and the row's place among the lanes' first. -/
def outG : List (Nat × Nat × Nat × Nat × Nat) := [(5059, 5051, 4959, 154528, 0), (5068, 5060, 4966, 154784, 8), (5077, 5069, 4973, 155040, 16), (5086, 5078, 4980, 155296, 24), (5094, 5087, 4987, 155552, 32), (5204, 5197, 5104, 156064, 40), (5213, 5206, 5111, 156320, 48), (5222, 5215, 5118, 156576, 56), (5231, 5224, 5125, 156832, 64), (5240, 5233, 5132, 157088, 72), (5354, 5347, 5250, 157600, 80), (5363, 5356, 5257, 157856, 88), (5372, 5365, 5264, 158112, 96), (5381, 5374, 5271, 158368, 104), (5390, 5383, 5278, 158624, 112)]
def outT (v : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.add 64) (.ternary .selp (.binary (.mulWide 32 false) (.var v) (.lit 4096)) (.lit 70774784) (.binary (.setp .lt 32 false) (.var v) (.lit 17279))) (.unary (.cvt 64 32 false) (.binary (.or 32) (.binary (.shl 32) orT (.lit 8)) (.binary (.and 32) (.binary (.shl 32) (.var 2) (.lit 4)) (.lit 240)))))) 64 300532992
/-- A lane's place in the block, and the test whether the block has it. -/
def plT (c : Nat) : Term := let z := Term.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.binary (.and 32) (.var 284) (.lit 3)) (.lit 1)) (.binary (.shr 32 false) (.var 2) (.lit 4))) hfT
  bif Nat.beq c 0 then z else .binary (.add 32) z (.lit c)
def geT (c : Nat) : Term := .binary (.setp .ge 32 false) (plT c) (.var 23676)
def outOk (x : Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (p, b, H, v, c) => (match line p with | (none, .st .weak (.sp .global) 4 a [_, _, _, _]) => (rd (bankAt p) a).any fun t => sameT (strip t) (outT v) | _ => false) &&
      (match line b with | (some (g, true), .bra q) => Nat.ble (headOf p) b && Nat.blt b p && (look (bankAt b) g).any fun t => sameT (strip t) (geT c) && t.avoids (ans b 0) (ans p 8) | _ => false) &&
      decide (predT H = [H - 5, H - 1]) && (cutOf H).isSome && domOk H [(H + 1, p + 1)] && Nat.blt H p && decide (headOfVar v = some H) && within path2 p && within path2 (H - 5) &&
      (match line (H - 5) with | (some (g, true), .bra q) => (look (bankAt (H - 5)) g).any fun t => sameT (strip t) (geT c) | _ => false) &&
      decide (((edge (H - 1) H).find? fun y => Nat.beq y.1 v) = some (v, some (.var (ans (H - 1) 0)))) && (match line (H - 1) with | (none, .ld .weak (.sp .global) 4 [_] _) => true | _ => false) &&
      (List.range (p + 1 - H)).all (fun j => !Nat.beq (H + j) 2947 && !inB (barLs 2) (H + j) && !Nat.beq (H + j) 2918)
theorem outs_ok : (outG.all outOk) = true := by decide +kernel
theorem or8_num : ∀ m < 32, ∀ l < 32, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [m, 8], AluOp.apply (.and 32) [AluOp.apply (.shl 32) [l, 4], 240]] = 256 * m + 16 * (l % 16) := by decide +kernel
theorem outT_eval {ρ : Valuation} {v B s r l n : Nat} (hB : ρ 1036 = B) (hB' : B + 371311872 ≤ 2 ^ 64) (hs : ρ 23532 = s) (hr : ρ 0 = r) (h1 : s < 8) (h2 : r < 2) (hl : ρ 2 = l) (hl2 : l < 32) (hn : ρ v = n) (hn2 : n < 2 ^ 32) : (outT v).eval ρ = B + outB (min n 17279) s r (16 * (l % 16)) := by
  rw [outT, show (300532992 : Int) = ((300532992 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, hn, hB, orT_eval hs hr (by omega) h2, hl, or8_num (2 * s + r) (by omega) l hl2, op_add, op_wide32, op_cvt, op_sel, op_lt]
  have e2 : (256 * (2 * s + r) + 16 * (l % 16)) % 2 ^ 32 % 2 ^ 64 = 256 * (2 * s + r) + 16 * (l % 16) := by omega
  rw [e2]
  have key : ∀ q ≤ 70774784, ((B + (q + (256 * (2 * s + r) + 16 * (l % 16))) % 2 ^ 64) % 2 ^ 64 + 300532992) % 2 ^ 64 = B + (300532992 + q + 256 * (2 * s + r) + 16 * (l % 16)) := fun q hq => by
    clear hn hn2 hl hs hr hB e2; omega
  unfold outB
  split <;> rename_i h3
  · rw [ite_eq_right (by decide), Nat.min_eq_left (by omega), Nat.mod_eq_of_lt hn2, show 4096 % 2 ^ 32 = 4096 by norm_num, key _ (by omega), Nat.mul_comm n 4096]
  · rw [ite_eq_left rfl, Nat.min_eq_right (by omega), key _ (by omega)]

/-- **Where a lane stores a row of results**: for the task's slice and its rank, in the row `v` that it has loaded at line `H - 1` as the origin of its place in the block, which the block has. -/
theorem out_at (TN : Totals W N) {i p b H v c : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (p, b, H, v, c) ∈ outG) (hpc : W.pc t i = p) :
    ∃ a xs, line (W.pc t i) = (none, .st .weak (.sp .global) 4 a xs) ∧ xs.length = 4 ∧ (W.st t i).val (env k d t) a = some (bufA k + outB (min (W.ρ t i v) 17279) (W.ρ t i 23532) (rk t) (16 * (ln t % 16))) ∧
      ∃ j < i, W.pc t j = H - 1 ∧ W.ρ t i v = W.ρ t (j + 1) (ans (H - 1) 0) ∧ tk W t j = tk W t i ∧ 2 * (wp t % 4) + ln t / 16 + 120 * ((wp t - 8) / 4) + c < W.ρ t i 23676 % 2 ^ 32 := by
  have T := W.way t
  have h := List.all_eq_true.1 outs_ok _ hx
  unfold outOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, blt_dec] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  have hl32 := ln_lt t
  have hrk := rk_lt t
  obtain ⟨n, -, -, hb, -, hs, hw⟩ := epi_job TN hi hp (.inr (by rw [hpc]; exact h8))
  have hs := hs (by rw [hpc]; have : ∀ x ∈ outG, within path1 x.1 = false := by decide
                    exact this _ hx)
  have hlow : ∀ x ∈ outG, 5000 < x.1 := by decide
  have hlow : 5000 < p := hlow _ hx
  have h24 : 24 ≤ W.pc t i := by omega
  have hN := W.nx (List.getElem?_eq_getElem hi)
  have hbuf := buf hi.le hp (by omega) (T.pc_lt hi)
  have hB' : bufA k + 371311872 ≤ 2 ^ 64 := (buf_room W).2.1
  have hln : ∀ {q : Nat}, q ≤ (W.runs t).length → W.Past t q → 24 ≤ W.pc t q → W.ρ t q 2 = ln t ∧ W.ρ t q 284 = wp t := fun h1 h2 h3 => ⟨(fit h1 h2 h3).1.base 2 rfl, (fit h1 h2 h3).1.base 284 rfl⟩
  obtain ⟨e2, e284⟩ := hln hi.le hp h24
  -- the test at the line's own branch
  have plv : ∀ {ρ : Valuation}, ρ 284 = wp t → ρ 2 = ln t → (plT c).eval ρ = 2 * (wp t % 4) + ln t / 16 + 120 * ((wp t - 8) / 4) + c := fun {ρ} q1 q2 => by
    have hc : ∀ x ∈ outG, x.2.2.2.2 ≤ 112 := by decide
    have hc : c ≤ 112 := hc _ hx
    have e1 : AluOp.apply (.shl 32) [AluOp.apply (.and 32) [wp t, 3], 1] = 2 * (wp t % 4) := by rw [op_shl _ _ _ (by decide) (by decide), op_and]; exact and_3 _ hw.2
    have e2 : AluOp.apply (.shr 32 false) [ln t, 4] = ln t / 16 := by rw [op_shr _ _ _ (by decide) (by decide)]; omega
    unfold plT
    cases h0 : Nat.beq c 0 with
    | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Term.eval, hfT_eval q1 hw, q1, q2, e1, e2, op_add]; omega
    | false => simp only [Bool.cond_false, Term.eval, hfT_eval q1 hw, q1, q2, e1, e2, op_add]; omega
  have gev : ∀ {ρ : Valuation}, ρ 284 = wp t → ρ 2 = ln t → ((geT c).eval ρ = 0 ↔ 2 * (wp t % 4) + ln t / 16 + 120 * ((wp t - 8) / 4) + c < ρ 23676 % 2 ^ 32) := fun {ρ} q1 q2 => by
    have hc : ∀ x ∈ outG, x.2.2.2.2 ≤ 112 := by decide
    have hc : c ≤ 112 := hc _ hx
    simp only [geT, Term.eval, plv q1 q2, op_ge]
    split
    · constructor
      · intro h; cases h
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; rfl
  have hge : 2 * (wp t % 4) + ln t / 16 + 120 * ((wp t - 8) / 4) + c < W.ρ t i 23676 % 2 ^ 32 := by
    split at h2
    swap
    · cases h2
    rename_i g q hbr
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    obtain ⟨⟨h2a, h2b⟩, h2c⟩ := h2
    obtain ⟨t0, h2d, h2e⟩ := (Option.any_eq_true _ _).1 h2c
    rw [Bool.and_eq_true] at h2e
    have := T.passed1 (i := i) (p := p) (q := b) hi.le hpc (hpc ▸ T.pc_lt hi) h2a h2b hbr h2d h2e.2
    rw [← strip_eval, sameT_eq h2e.1] at this
    exact (gev e284 e2).1 this
  -- back to the head behind the load
  obtain ⟨jH, f1, f2, f3⟩ := T.since_dom h5 hi.le (by rw [show (W.st t i).pc = p from hpc]; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
  have f2 : W.pc t jH = H := f2
  obtain ⟨m, rfl⟩ : ∃ m, jH = m + 1 := by
    cases jH with
    | zero => exfalso; have h9 : W.pc t 0 = 0 := T.pc0; have : ∀ x ∈ outG, 5 < x.2.2.1 := by decide
              have := this _ hx; dsimp only at this; omega
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hHl : H < len := by have := T.pc_lt (i := m + 1) (by omega); change W.pc t (m + 1) < len at this; omega
  have fr : ∀ q, m + 1 ≤ q → q ≤ i → H ≤ W.pc t q ∧ W.pc t q < p + 1 := fun q q1 q2 => by
    rcases Nat.lt_or_eq_of_le q1 with q3 | q3
    · have := f3 q q3 q2
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change H ≤ (W.st t q).pc ∧ (W.st t q).pc < p + 1; omega
    · rw [← q3, f2]; omega
  have fr2 : ∀ q, m + 1 ≤ q → q ≤ i → W.pc t q ≠ 2947 ∧ W.pc t q ∉ barLs 2 := fun q q1 q2 => by
    obtain ⟨q3, q4⟩ := fr q q1 q2
    have := List.all_eq_true.1 h13 (W.pc t q - H) (List.mem_range.2 (by omega))
    rw [show H + (W.pc t q - H) = W.pc t q by omega] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨fun h => by rw [h] at this; exact absurd this.1.1 (by decide), fun h => by rw [inB_iff.2 h] at this; exact absurd this.1.2 (by decide)⟩
  have k1 : W.ρ t i 23676 = W.ρ t (m + 1) 23676 := T.hold_ans (K := 2947) (k := 0) (by decide) (by decide) f1.le hi.le fun q q1 q2 => (fr2 q q1 q2.le).1
  have hH100 : ∀ x ∈ outG, 5 < x.2.2.1 ∧ 2960 ≤ x.2.2.1 - 5 ∧ 100000 ≤ x.2.2.2.1 := by decide
  obtain ⟨-, hH5, hv100⟩ := hH100 _ hx
  dsimp only at hH5 hv100
  have k2 : W.ρ t i v = W.ρ t (m + 1) v := T.same h7 hv100 f1.le hi.le fun q q1 q2 h => by
    have := f3 q q1 q2
    rw [show (W.st t q).pc = H from h] at this
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
  have hcame := came_from W hm f2 hHl h4
  rw [h3] at hcame
  have hload : W.pc t m = H - 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcame
    rcases hcame with hcame | hcame
    · exfalso
      split at h10
      swap
      · cases h10
      rename_i g q hbr
      obtain ⟨t0, h2d, h2e⟩ := (Option.any_eq_true _ _).1 h10
      have h14 := (took_br hm hcame hbr h2d).1 (by rw [f2]; omega)
      obtain ⟨u2, u284⟩ := hln hm.le (hp.mono (by omega)) (by omega)
      rw [← strip_eval, sameT_eq h2e] at h14
      refine h14 ((gev u284 u2).2 ?_)
      have k3 : W.ρ t (m + 1) 23676 = W.ρ t m 23676 := keep_ans W hm (by decide) (.inl (by rw [hcame]; unfold ans; omega))
      rw [← k3, ← k1]; exact hge
    · exact hcame
  have k3 : W.ρ t (m + 1) v = W.ρ t (m + 1) (ans (H - 1) 0) := by
    have q1 := T.enters' hm hload f2 rfl (List.mem_of_find?_eq_some h11)
    rw [q1]
    split at h12
    · rename_i d0 a0 hld
      have q2 := T.gave hm (k := 0) (r := d0) (by rw [show (W.st t m).pc = H - 1 from hload, hld]; rfl) (by decide)
      rw [show (W.st t m).pc = H - 1 from hload] at q2
      rw [q2]
      simp [Term.eval, bump, hld, Instr.dsts, ans]
    · cases h12
  obtain ⟨a, xs, hl, hlen, tm, hrd, hsm⟩ : ∃ a xs, line p = (none, .st .weak (.sp .global) 4 a xs) ∧ xs.length = 4 ∧ ∃ tm, rd (bankAt p) a = some tm ∧ sameT (strip tm) (outT v) = true := by
    split at h1
    · rename_i a x1 x2 x3 x4 hl
      obtain ⟨tm, q1, q2⟩ := (Option.any_eq_true _ _).1 h1
      exact ⟨a, _, hl, rfl, tm, q1, q2⟩
    · cases h1
  have hn32 : W.ρ t i v < 2 ^ 32 := by
    obtain ⟨g1, -⟩ := World.wide facts_ok ranges_ok owed_ok hi.le hp (owed_all TN t i hi.le hp)
    have hmem : (v, (⟨0, 0, 4294967295, 1, 0⟩ : Iv)) ∈ ranges ++ owed := by
      have : ∀ x ∈ outG, (x.2.2.2.1, (⟨0, 0, 4294967295, 1, 0⟩ : Iv)) ∈ ranges := by decide +kernel
      exact List.mem_append_left _ (this _ hx)
    have := (inIv_zero (starts_ok W t) (g1 _ hmem) rfl).2.1
    exact Nat.lt_succ_of_le this
  refine ⟨a, xs, (congrArg line hpc).trans hl, hlen, ?_, m, by omega, hload, k2.trans k3, ?_, hge⟩
  · rw [rd_ok hN.win hN.lt32 hN.on.2 (show rd (bankAt (W.st t i).pc) a = some tm by rw [show (W.st t i).pc = p from hpc]; exact hrd), ← strip_eval, sameT_eq hsm,
      outT_eval hbuf hB' rfl (rank_at hi hp h24) (by omega) hrk e2 hl32 rfl hn32]
  · have key : ∀ q, m + 1 ≤ q → q ≤ i → tk W t q = tk W t (m + 1) := by
      intro q q1
      induction q, q1 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ q q1 ih =>
        intro q2
        rw [← ih (by omega)]
        change cntL _ _ _ = _
        rw [cntL_step, ite_eq_right (show ¬(W.st t q).pc ∈ barLs 2 from (fr2 q q1 (by omega)).2)]; rfl
    rw [key i f1.le le_rfl]
    change _ = cntL _ _ _
    rw [cntL_step, ite_eq_right]; · rfl
    rw [show (W.st t m).pc = H - 1 from hload]
    intro h
    have : ∀ x ∈ outG, x.2.2.1 - 1 ∉ barLs 2 := by decide
    exact this _ hx h
end Lachesis.MegaMoe.Epi
