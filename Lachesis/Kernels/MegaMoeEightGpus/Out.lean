import Kernels.MegaMoeEightGpus.Ranges
import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.Rooms

/-!
# The last loop's half rows, and where a lane stores

Warp `w` of the last eight, in block `c`, takes half row `148 (w - 8) + c` of the output, then every 1184th after it: half `h % 2` of row `h / 2`. A lane has 112 of the half's 3,584 numbers, 8 in each of 14 stores. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

private theorem cnt_kept {st : Nat → State} {K i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h1 | rfl
    · simp only [cnt, h j (by omega) (by omega), ite_false, Nat.add_zero]; exact ih (by omega) fun m h2 h3 => h m h2 (by omega)
    · rfl
theorem d5800 : domOk 5800 [(5801, 6483)] = true := by decide +kernel
theorem d5830 : domOk 5830 [(5831, 6483)] = true := by decide +kernel
theorem d5835 : domOk 5835 [(5836, 6483)] = true := by decide +kernel
theorem own5835 : ((List.range len).all fun q => !ownBy q 164000 || Nat.beq q 5835) = true := by decide +kernel
theorem ou0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5835, 0), (6492, 6502, 0)]) [(5835, 1)] q = true := tab_ok (by decide +kernel)
/-- The last loop is for the last eight warps. -/
theorem last_role : ((List.range 683).all fun j => Nat.beq (roleAt (5800 + j) % 2 ^ 16) 0) = true := by decide +kernel

/-- The output, as the launch names it: its ninth allocation. -/
theorem out_alloc (W : World k C) : ∃ B, k.ℓ.allocs[8]? = some B ∧ Arr.output.addr k.g = B.base ∧ B.size = 14336 * k.rows ∧ B.base + B.size ≤ 2 ^ 64 := by
  have ht := congrArg (·[8]?) W.set.host.tensors
  rw [List.getElem?_append_right (by simp)] at ht
  simp only [List.getElem?_map, List.length_replicate, Nat.sub_self, arrs, List.getElem?_cons_zero, Option.map_some] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  refine ⟨B, hB, ?_, ?_, (W.set.admits.below B (List.mem_of_getElem? hB)).le⟩
  · unfold Arr.addr base; rw [show 8 + Arr.nth .output = 8 from rfl, hB]; rfl
  · rw [hs]; show 2 * 7168 * k.rows = _; omega
theorem out_room (W : World k C) : k.ℓ.Buffer (Arr.output.addr k.g) (14336 * k.rows) ∧ Arr.output.addr k.g + 14336 * k.rows ≤ 2 ^ 64 ∧ 16 ∣ Arr.output.addr k.g ∧ 0 < k.rows ∧ k.rows ≤ 2048 := by
  obtain ⟨B, hB, ha, hs, h64⟩ := out_alloc W
  have hr := W.set.host.rows
  exact ⟨⟨B, List.mem_of_getElem? hB, by omega, by omega⟩, by omega, W.set.host.aligned .output, by omega, by omega⟩

/-- **The number of rows**, as every thread of the last part has it. -/
theorem rows_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5801 ≤ W.pc t i ∧ W.pc t i < 6483) : W.ρ t i 46500 = k.rows := by
  have T := W.way t
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5800 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p5800 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 5155) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 5800) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 5800 0) = _
  rw [h6, h5]
  have hr := (out_room W).2.2.2.2
  change k.rows / 256 ^ 0 % 256 ^ 4 = k.rows
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hr (by decide))

/-- **The output's address**, likewise. -/
theorem out_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5831 ≤ W.pc t i ∧ W.pc t i < 6483) : W.ρ t i 46740 = Arr.output.addr k.g := by
  have T := W.way t
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5830 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p5830 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 5182) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 5830) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 5830 0) = _
  rw [h6, h5, W.set.host.output]
  obtain ⟨-, hr, -, h0, -⟩ := out_room W
  change Arr.output.addr k.g / 256 ^ 0 % 256 ^ 8 = _
  have h8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by omega)

/-- Whoever is in the last loop is of the last eight warps. -/
theorem World.tail_warp {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5800 ≤ W.pc t i ∧ W.pc t i < 6483) : 8 ≤ wp t := by
  have h1 := (fit hi hp (by omega)).2
  have h2 := List.all_eq_true.1 last_role (W.pc t i - 5800) (List.mem_range.2 (by omega))
  rw [show 5800 + (W.pc t i - 5800) = W.pc t i by omega, Nat.beq_eq] at h2
  by_contra h3
  have h4 := Nat.testBit_mod_two_pow (roleAt (W.pc t i)) 16 (2 * wp t + rk t)
  have := rk_lt t
  rw [h2, h1, Nat.zero_testBit, decide_eq_true (by omega)] at h4; cases h4

private theorem lane_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 2 = ln t := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
private theorem cta_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl

theorem less_of {a b : Nat} (hb : b < 2 ^ 32) (h : ¬b % 2 ^ 32 ≤ a % 2 ^ 32) : a % 2 ^ 32 < b := by omega
theorem half0 {w c : Nat} (hw : 8 ≤ w ∧ w < 16) (hc : c < 148) : ((w + 4294967288) % 2 ^ 32 * 148 + c) % 2 ^ 32 = 148 * (w - 8) + c := by omega
theorem twice_mod {r : Nat} (h : r ≤ 2048) : (r * 2 ^ 1) % 2 ^ 32 = 2 * r := by omega

/-- **Which half row a lane is at**, at the loop's head: by its warp, its block, and how often it has been there; and there is such a row. -/
theorem half_head {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5835) : W.ρ t i 164000 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5835 i ∧ W.ρ t i 164000 < 2 * k.rows := by
  have hw : 8 ≤ wp t := W.tail_warp hi hp (by omega)
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 164000 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5835 i ∧ W.ρ t i 164000 < 2 * k.rows) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  have T := W.way t
  have hc := W.set.cta t
  have hw16 := W.wp_lt t
  have hR := (out_room W).2.2.2.2
  have hpr : W.pc t j = 5834 ∨ W.pc t j = 6481 := by
    have h : predT 5835 = [5834, 6481] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have hr := rows_at hj.le hpj (by omega)
  have hb : 2 * k.rows < 2 ^ 32 := by omega
  rcases hpr with h | h
  · have e := edge_far W hj h hq (edge_eq% 5834 5835) (v := 164000) (by find) (by decide)
    have c := passed_br (q := 5808) (r := 5160) (z := 6486) (c := (.binary (.setp .ge 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 148) (.unary .mov (.var 3))) (.binary (.shl 32) (.var 46500) (.lit 1)))) hj.le h (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    have F : W.ρ t j 284 = wp t := (fit hj.le hpj (by omega)).1.base 284 rfl
    have h1 := T.pot ou0 (i := j) hj.le (a := 0) (by rw [show (W.st t j).pc = 5834 from h]; decide) (by rw [show (W.st t j).pc = 5834 from h]; decide +kernel)
    simp only [weigh] at h1
    have h2 : cnt (W.st t) 5835 (j + 1) = 0 := by
      simp only [cnt, show (W.st t j).pc = 5834 from h]; simp at h1 ⊢; omega
    simp only [Term.eval, op_mov, op_add, op_mad, op_ge, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), hr, twice_mod hR, F, cta_at hj.le, half0 ⟨hw, hw16⟩ hc] at c e
    rw [e, h2]
    have := less_of hb (ite01 c)
    omega
  · have e := edge_far W hj h hq (edge_eq% 6481 5835) (v := 164000) (by find) (by decide)
    have c := (took_br hj h (r := 5761) (q := 5835) (c := (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 164000) (.lit 1184)) (.binary (.shl 32) (.var 46500) (.lit 1)))) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_add, op_lt, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), hr, twice_mod hR] at c e
    have c := ite10 c
    obtain ⟨j0, h1, h2, h3⟩ := T.since_dom d5835 hj.le (by rw [show (W.st t j).pc = 6481 from h]; decide) (by rw [show (W.st t j).pc = 6481 from h]; decide)
    have h4 := ih j0 h1.le h2 (hpj.mono h1.le)
    have h5 : W.ρ t j 164000 = W.ρ t j0 164000 := T.hold (H := 5835) (v := 164000) (fun q hq ho => by
      have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hj.le fun m h4 h5 h6 => by have := h3 m h4 h5; rw [h6] at this; cases this
    have h6 : cnt (W.st t) 5835 (j + 1) = cnt (W.st t) 5835 j0 + 1 := by
      have h7 : cnt (W.st t) 5835 (j0 + 1) = cnt (W.st t) 5835 j0 + 1 := by simp only [cnt, show (W.st t j0).pc = 5835 from h2, ite_true]
      rw [← h7]
      exact cnt_kept (by omega) fun m h8 h9 h10 => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h9) with h11 | h11
        · have := h3 m (by omega) h11.le; rw [h10] at this; cases this
        · subst h11; rw [show (W.st t m).pc = 6481 from h] at h10; cases h10
    rw [e, h6]
    rw [h5] at c ⊢
    omega

/-- A line of the loop, since its head. -/
theorem half_since {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 5835 < W.pc t i ∧ W.pc t i < 6483) : ∃ j < i, W.pc t j = 5835 ∧ W.ρ t i 164000 = W.ρ t j 164000 ∧ cnt (W.st t) 5835 i = cnt (W.st t) 5835 j + 1 ∧ ∀ m, j < m → m ≤ i → 5835 < W.pc t m ∧ W.pc t m < 6483 := by
  have T := W.way t
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5835 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h3 : ∀ m, j < m → m ≤ i → 5835 < W.pc t m ∧ W.pc t m < 6483 := fun m a b => by
    have := h3 m a b
    change within _ (W.pc t m) = true at this
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
  have no : ∀ m, j < m → m ≤ i → W.pc t m ≠ 5835 := fun m a b => by have := h3 m a b; omega
  refine ⟨j, h1, h2, T.hold (H := 5835) (v := 164000) (fun q hq ho => by
      have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi no, ?_, h3⟩
  have h7 : cnt (W.st t) 5835 (j + 1) = cnt (W.st t) 5835 j + 1 := by simp only [cnt, show (W.st t j).pc = 5835 from h2, ite_true]
  rw [← h7]
  exact cnt_kept (by omega) fun m a b => no m (by omega) (by omega)

/-- **Which half row a lane is at**, anywhere in a round. -/
theorem half_is {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5835 < W.pc t i ∧ W.pc t i < 6483) : 8 ≤ wp t ∧ W.ρ t i 164000 + 1184 = 148 * (wp t - 8) + t.1 + 1184 * cnt (W.st t) 5835 i ∧ W.ρ t i 164000 < 2 * k.rows ∧ W.ρ t i 164000 % 2 = t.1 % 2 := by
  obtain ⟨j, h1, h2, h3, h4, -⟩ := half_since hi h
  obtain ⟨h5, h6⟩ := half_head (by omega) (hp.mono h1.le) h2
  exact ⟨W.tail_warp hi hp (by omega), by omega, by omega, by omega⟩

/-- The fourteen stores of a half row. -/
def outLs : List Nat := [6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478]
/-- Their addresses. -/
def outT (n : Nat) : Term := let l := Term.ternary (.madLo 32) (.binary (.and 32) (.var 3) (.lit 1)) (.lit 3584) (.binary (.shl 32) (.var 2) (.lit 3))
  .disp (.binary (.add 64) (.binary (.add 64) (.var 46740) (.binary (.mulWide 32 false) (.binary (.shr 32 false) (.var 164000) (.lit 1)) (.lit 14336))) (.binary (.mulWide 32 false) (bif Nat.beq n 0 then l else .binary (.add 32) l (.lit (256 * n))) (.lit 2))) 64 0
theorem outs_ok : (outLs.zipIdx.all fun (p, n) => (gtaps (line p).2).all fun x => Nat.beq x.2 16 && (rd (bankAt p) x.1).any fun t => sameT (strip t) (outT n)) = true := by decide +kernel
theorem out_num {o h c l n R : Nat} (h1 : o + 14336 * R ≤ 2 ^ 64) (h2 : h < 2 * R) (hc : h % 2 = c % 2) (h3 : l < 32) (h4 : n < 14) (h5 : R ≤ 2048) :
    ((((o + h % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 * (14336 % 2 ^ 32)) % 2 ^ 64 + (3584 * (c % 2) + 8 * l + 256 * n) % 2 ^ 32 * (2 % 2 ^ 32)) % 2 ^ 64 + 0) % 2 ^ 64) = o + 7168 * h + 16 * l + 512 * n := by
  obtain ⟨a, b, rfl, hb⟩ : ∃ a b, h = 2 * a + b ∧ b < 2 := ⟨h / 2, h % 2, by omega, by omega⟩
  rw [← hc, show (2 * a + b) % 2 = b by omega, show (2 * a + b) % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 = a by omega, show (3584 * b + 8 * l + 256 * n) % 2 ^ 32 = 3584 * b + 8 * l + 256 * n by omega, show 14336 % 2 ^ 32 = 14336 by decide, show 2 % 2 ^ 32 = 2 by decide]
  rw [Nat.mod_eq_of_lt (show o + a * 14336 < 2 ^ 64 by omega), Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
theorem nums_num {c l : Nat} (hl : l < 32) {n : Nat} (hn : n < 14) : ((((c &&& 1) % 2 ^ 32 * 3584 + l * 2 ^ 3 % 2 ^ 32) % 2 ^ 32 + 256 * n) % 2 ^ 32 = 3584 * (c % 2) + 8 * l + 256 * n) ∧ ((c &&& 1) % 2 ^ 32 * 3584 + l * 2 ^ 3 % 2 ^ 32) % 2 ^ 32 = 3584 * (c % 2) + 8 * l + 256 * 0 := by
  rw [Nat.and_one_is_mod]; omega
theorem outT_eval {ρ : Valuation} {o h c l n R : Nat} (h1 : o + 14336 * R ≤ 2 ^ 64) (h2 : h < 2 * R) (hc : h % 2 = c % 2) (h3 : l < 32) (h4 : n < 14) (h5 : R ≤ 2048) (e1 : ρ 46740 = o) (e2 : ρ 164000 = h) (e3 : ρ 3 = c) (e4 : ρ 2 = l) :
    (outT n).eval ρ = o + 7168 * h + 16 * l + 512 * n := by
  obtain ⟨k1, k2⟩ := nums_num (c := c) h3 h4
  rw [outT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  by_cases h0 : n = 0
  · subst h0
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    simp only [Term.eval, op_add, op_mad, op_and, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), e1, e2, e3, e4]
    rw [k2]; exact out_num h1 h2 hc h3 h4 h5
  · rw [show Nat.beq n 0 = false from by rw [beq_dec, decide_eq_false h0], Bool.cond_false]
    simp only [Term.eval, op_add, op_mad, op_and, op_wide32, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), e1, e2, e3, e4]
    rw [k1]; exact out_num h1 h2 hc h3 h4 h5

/-- **The address of store `n`** of a half row. -/
theorem out_val {t : Thread k} {i n : Nat} {x : Src Nat × Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) (hx : x ∈ gtaps (line (W.pc t i)).2) :
    (W.st t i).val (env k t) x.1 = some (Arr.output.addr k.g + 7168 * W.ρ t i 164000 + 16 * ln t + 512 * n) ∧ x.2 = 16 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr := (by decide : ∀ p ∈ outLs, 5835 < p ∧ p < 6483) _ (List.mem_of_getElem? hn)
  have h := List.all_eq_true.1 (List.all_eq_true.1 outs_ok (W.pc t i, n) (List.mk_mem_zipIdx_iff_getElem?.2 hn)) x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h16, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨-, -, h3, h3'⟩ := half_is hi.le hp hr
  obtain ⟨-, hB, -, -, hR⟩ := out_room W
  refine ⟨?_, h16⟩
  rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]
  exact congrArg some (outT_eval hB h3 h3' (ln_lt t) (List.getElem?_eq_some_iff.1 hn).1 hR (out_at hi.le hp ⟨by omega, by omega⟩) rfl (cta_at hi.le) (lane_at hi.le))

theorem outs_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.pc t i ∈ outLs) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a m, (W.st t i).val (env k t) x.1 = some a ∧ x.2 = 16 ∧ a = Arr.output.addr k.g + 16 * m ∧ m < 896 * k.rows := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
  have hn8 : n < 14 := (List.getElem?_eq_some_iff.1 hn).1
  obtain ⟨h1, h2⟩ := out_val hi hp hn hx
  obtain ⟨-, -, h3, -⟩ := half_is hi.le hp ((by decide : ∀ p ∈ outLs, 5835 < p ∧ p < 6483) _ hc)
  have := ln_lt t
  exact ⟨_, 448 * W.ρ t i 164000 + ln t + 32 * n, h1, h2, by omega, by omega⟩

/-- **The stores of the last part lie in the output.** -/
theorem outs_elems (W : World k C) {t : Thread k} {a m : Nat} {xs : Nat} (h1 : a = Arr.output.addr k.g + 16 * m) (h2 : m < 896 * k.rows) {z : Nat} (hz : z * xs = 16) : ∃ ls, (env k t).elems (.sp .global) z xs a = some ls := by
  obtain ⟨hB, h64, ⟨q, hq⟩, -⟩ := out_room W
  have h4 : a + 16 ≤ Arr.output.addr k.g + 14336 * k.rows := by omega
  have h5 : a % 16 = 0 := by omega
  obtain ⟨l, g1, -⟩ := W.set.allocAt hB (a := a) (al := 16) (by omega) h4 (by decide) h5
  simp only [Env.elems, W.set.global, hz, g1, Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Option.isSome_iff_exists.1 (Front.mapM_isSome fun p hp => Front.mapM_isSome fun b hb => ?_)
  rw [List.mem_range] at hp hb
  have : p * z + b < 16 := by
    calc p * z + b < p * z + z := by omega
      _ = z * (p + 1) := by ring
      _ ≤ z * xs := Nat.mul_le_mul_left _ hp
      _ = 16 := hz
  obtain ⟨l, g2, -⟩ := W.set.allocAt hB (a := a + p * z + b) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
  rw [g2]; rfl
end Lachesis.MegaMoeEightGpus
