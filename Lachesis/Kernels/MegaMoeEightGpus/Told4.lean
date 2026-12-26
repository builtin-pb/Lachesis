import Kernels.MegaMoeEightGpus.ToldWant
import Kernels.MegaMoeEightGpus.ToldB

/-! # The two passes over the rows

A row has six places, each for an expert. Lane `l` of warp `w` in block `c` counts one place of one row: `item t = 120 c + 30 w + l` is six times the row and the place. Lanes 30 and 31 count nothing, and as there are 148 blocks with four such warps, and at most 2,048 rows, no lane goes round twice. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The row and place that a lane counts: six times the row, and the place. -/
def item (t : Thread k) : Nat := 120 * t.1.val + 30 * wp t + ln t
/-- The expert that the rank's row `x / 6` names at its place `x % 6`. -/
def expertAt (k : Job) (C : Calls) (x : Nat) : Nat := C.expert k.j k.r (x / 6) (x % 6)
/-- Expert `e`'s count in block `c`'s shared memory. -/
def cword (k : Job) (c e : Nat) : List Loc := (List.range 4).map fun j => sm k c (4 * e + j)
theorem mem_wd {c e c' o : Nat} : sm k c' o ∈ cword k c e ↔ c' = c ∧ o / 4 = e := by
  unfold cword
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, h1, h2⟩; obtain ⟨rfl, rfl⟩ := sm_inj h2; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨o % 4, by omega, by congr 1; omega⟩

/-- **What the launch reads of its own rows' experts, behind its wait for the writer (line 279), are the call's.** -/
def Experts (W : World k C) : Prop := ∀ {e : W.E} {t : Thread k} {i j x w : Nat} {b : Access Loc Empty .thread}, W.H.ev e = .own t (t, i) j (.acc b) → 279 < W.pc t i → W.H.Reads e → x < 6 * k.rows → w = 4 ∨ w = 8 → W.H.fp e = wordAt k.r (At.expert + 8 * x) w → W.H.rv e = .num (expertAt k C x % 2 ^ (8 * w))

/-- The passes: the head of the loop, the line before it, the line that goes back and its head, the number of the warp's first row. -/
def passes : List (Nat × Nat × Nat × Nat × Nat) := [(298, 297, 316, 313, 103072), (445, 444, 484, 481, 104608)]
def baseT : Term := .binary (.mulLo 32) (.binary (.add 32) (.var 284) (.binary (.shl 32) (.var 3) (.lit 2))) (.lit 5)
def tell_backT (v : Nat) : Term := .binary (.setp .lt 32 false) (.binary (.add 32) (.var v) (.lit 2960)) (.var 2388)
def sixT : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.unary .mov (.var 2)) (.lit 2863311531)) (.lit 2)
/-- A lane without a row or a place. -/
def noneT (v : Nat) : Term := .binary (.or 1) (.binary (.setp .ge 32 false) (.binary (.add 32) (.var v) sixT) (.var 2388)) (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 29))
/-- Where a row's expert is. -/
def whoT (v : Nat) : Term := .disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.var v) (.lit 6) (.unary .mov (.var 2))) (.lit 8))) 64 293183232
theorem passes_ok : (passes.all fun (H, e, L, _, v) => decide (predT H = [e, L]) && (cutOf H).isSome && ((edge e H).any fun (x, u) => Nat.beq x v && u.any fun u => sameT (strip u) baseT && u.avoids (ans e 0) (ans e 8)) &&
    (match line L with | (some (r, true), .bra z) => Nat.beq z H && decide (look (bankAt L) r = some (tell_backT v)) | _ => false) && decide (headOfVar v = some H)) = true := by decide +kernel
theorem passes_once : (passes.all fun (H, e, _) => onceOk 485 [e] [(H, 486)]) = true := by decide +kernel
theorem z485 : ∀ q < tlen, potOk (tab [(0, 485, 0)]) [(485, 1)] q = true := tab_ok (by decide +kernel)
theorem passes_dom : (passes.all fun (H, _, _, h, _) => domOk H [(H + 1, h + 4)]) = true := by decide +kernel
theorem d286 : domOk 286 [(287, 493)] = true := by decide +kernel
theorem count_lines : line 306 = (none, .ld .weak (.sp .global) 4 [203] (.disp 202 64 293183232)) ∧ line 453 = (none, .ld .weak (.sp .global) 8 [324] (.disp 323 64 293183232)) ∧ rd (bankAt 306) (.disp 202 64 293183232) = some (whoT 103072) ∧ rd (bankAt 453) (.disp 323 64 293183232) = some (whoT 104608) ∧
    line 312 = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) 208 (.disp 207 32 0) [.imm 1]) ∧ line 460 = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) 330 (.disp 329 32 0) [.imm 1]) := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem count_tests : (line 302 = (some (199, true), .bra 313) ∧ look (bankAt 302) 199 = some (noneT 103072)) ∧ (line 449 = (some (320, true), .bra 481) ∧ look (bankAt 449) 320 = some (noneT 104608)) ∧
    (line 308 = (some (204, true), .bra 313) ∧ look (bankAt 308) 204 = some (.binary (.setp .gt 32 false) (.var 2548) (.lit 383))) ∧ (line 456 = (some (326, true), .bra 481) ∧ look (bankAt 456) 326 = some (.binary (.setp .gt 32 false) (.unary (.cvt 32 64 false) (.var 3724)) (.lit 383))) ∧
    headOf 312 = 298 ∧ headOf 460 = 445 ∧ headOf 306 = 298 ∧ headOf 453 = 445 ∧ headOf 302 = 298 ∧ headOf 449 = 445 ∧ headOf 308 = 298 ∧ headOf 456 = 445 := by decide +kernel
theorem count_ops : rd (bankAt 312) (.disp 207 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.var 2548) (.lit 2))) 32 0) ∧ rd (bankAt 460) (.disp 329 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.unary (.cvt 32 64 false) (.var 3724)) (.lit 2))) 32 0) := by decide +kernel

theorem base_num {w c : Nat} (hw : w < 16) (hc : c < 148) : (w + c * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 * 5 % 2 ^ 32 = 5 * w + 20 * c := by omega
theorem back_num {w c R : Nat} (hw : w < 16) (hc : c < 148) (hR : R ≤ 2048) : ¬(5 * w + 20 * c + 2960) % 2 ^ 32 % 2 ^ 32 < R % 2 ^ 32 := by
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (show 5 * w + 20 * c + 2960 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show R < 2 ^ 32 by omega)]; omega
theorem six_num {l : Nat} (hl : l < 32) : l % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 = l / 6 := by interval_cases l <;> rfl
theorem few_or_none {n : Nat} (h : n < 384 ∨ n = 2 ^ 64 - 1) (_ : True) (h1 : n % 2 ^ 32 ≤ 383) : n < 384 := h.resolve_right fun e => by rw [e] at h1; exact absurd h1 (by decide)
theorem cell_num {r n : Nat} (hr : r < 2) (hn : n < 384) : ((((r * 2 ^ 24 + 1024) % 2 ^ 64 + n % 2 ^ 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32) + 0) % 2 ^ 32 = r * 2 ^ 24 + 1024 + 4 * n := by omega
theorem cell_num' {r n : Nat} (hr : r < 2) (hn : n < 384) : ((((r * 2 ^ 24 + 1024) % 2 ^ 64 + n % 2 ^ 64 % 2 ^ 64 % 2 ^ 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32) + 0) % 2 ^ 32 = r * 2 ^ 24 + 1024 + 4 * n := by omega
theorem none_num {w c l R : Nat} (hw : w < 16) (hc : c < 148) (hl : l < 32) (hR : R ≤ 2048) : R % 2 ^ 32 ≤ (5 * w + 20 * c + l / 6) % 2 ^ 32 % 2 ^ 32 ↔ 6 * R ≤ 120 * c + 30 * w + l := by
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (show 5 * w + 20 * c + l / 6 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show R < 2 ^ 32 by omega)]; omega

namespace Setup
variable (h : Setup k C)
include h
/-- A row's place names one of the 384 experts, or none. -/
theorem names_one {x : Nat} (hx : x < 6 * k.rows) : expertAt k C x < 384 ∨ expertAt k C x = 2 ^ 64 - 1 := by
  obtain ⟨_, hc, -⟩ := h.all
  exact (hc.experts _ _ h.rows _ h.gpu (x / 6) (by omega) (x % 6) (Nat.mod_lt _ (by decide))).1
end Setup

namespace World
theorem fp_cword {e : W.E} {t : Thread k} {r : k.Th × Nat} {j c x : Nat} {op : Op Empty .thread} (h : W.H.ev e = .own t r j (.acc ⟨cword k c x, op⟩)) : W.H.fp e = cword k c x := by
  rw [fp_acc h]
  unfold cword
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  show byteOf k.S (sm k c _) = _
  rw [sm_def]; exact byteOf_own (by intro _ _ h; cases h)

/-- The number of rows, as the counting lanes have it. -/
theorem rows_at' {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 287 ≤ W.pc t i ∧ W.pc t i < 493) : W.ρ t i 2388 = k.rows := by
  have T := W.way t
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d286 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p286 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 186) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 286) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 286 0) = _
  rw [h6, h5]
  have hr := W.set.rows_le
  change k.rows / 256 ^ 0 % 256 ^ 4 = k.rows
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hr (by decide))

/-- **Each pass is one round**, from the warp's own first row. -/
theorem base_at {H e L h' v : Nat} (hx : (H, e, L, h', v) ∈ passes) {t : Thread k} : ∀ {i : Nat}, i ≤ (W.runs t).length → W.Past t i → W.pc t i = H → W.ρ t i v = 5 * wp t + 20 * t.1.val ∧ ∃ m, i = m + 1 ∧ W.pc t m = e := by
  have T := W.way t
  have h := List.all_eq_true.1 passes_ok _ hx
  have hd := List.all_eq_true.1 passes_dom _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hv⟩ := h
  have hb : H < tlen ∧ H ≠ 0 ∧ e + 1 = H ∧ 287 ≤ e ∧ L + 1 ≠ H ∧ 287 ≤ L ∧ L < 493 ∧ 100000 ≤ v ∧ h' + 3 = L ∧ H < h' := by
    simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp hpc
  have hsk : i ≠ 0 := by
    rintro rfl
    have := T.pc0.symm.trans hpc
    rcases (W.set.text t).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at this <;> [exact b2 this.symm; (rw [← this] at b1; exact absurd b1 (by decide))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsk
  have hm : m < (W.runs t).length := hi
  have hpm := hp.mono (Nat.le_succ m)
  have hpr := came_from W hm hpc b1 b2 h2
  rw [h1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · refine ⟨?_, m, rfl, h⟩
    obtain ⟨⟨x, u⟩, h5, h6⟩ := List.any_eq_true.1 h3
    rw [Bool.and_eq_true, Nat.beq_eq] at h6
    obtain ⟨rfl, h6⟩ := h6
    obtain ⟨u', rfl, h6⟩ := (Option.any_eq_true _ _).1 h6
    replace h6 : (sameT (strip u') baseT && u'.avoids (ans e 0) (ans e 8)) = true := h6
    rw [Bool.and_eq_true] at h6
    rw [edge_far W hm h hpc rfl h5 h6.2, ← strip_eval, sameT_eq h6.1]
    simp only [baseT, Term.eval, op_add, op_mul, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), (wp_num hm.le hpm (by omega)).1, (tid_num hm.le).2]
    exact base_num (W.wp_lt t) (W.set.cta t)
  · exfalso
    split at h4
    swap
    · cases h4
    rename_i r z hl
    rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h4
    obtain ⟨rfl, h4⟩ := h4
    have hc := (took_br hm h hl h4).1 (by rw [hpc]; omega)
    -- the round's own number
    obtain ⟨j, g1, g2, g3⟩ := T.since_dom hd hm.le (by rw [show (W.st t m).pc = L from h]; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by rw [show (W.st t m).pc = L from h]; unfold tlen; omega)
    have g4 := (ih j (by omega) (by omega) (hp.mono (by omega)) g2).1
    have g5 := T.same hv b8 g1.le hm.le fun n h5 h6 h7 => by
      have := g3 n h5 h6
      rw [h7] at this
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
    have hr := W.set.rows_le
    have h7 := W.set.cta t
    have h8 := W.wp_lt t
    simp only [tell_backT, Term.eval, op_add, op_lt, rows_at' hm.le hpm (by omega), g5, g4] at hc
    rw [ite_eq_right (back_num h8 h7 hr)] at hc
    exact hc rfl

/-- A line before 485 that is left for good is visited once. -/
theorem once_before {K p q : Nat} (z : ∀ q < tlen, potOk (tab [(0, K, 0)]) [(K, 1)] q = true) (hK : K < tlen) (h : onceOk K [p] [(q, K + 1)] = true) (hp : p < K) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = p) (h2 : W.pc t j = p) : i = j := by
  have T := W.way t
  have zero : ∀ {i}, i < (W.runs t).length → W.pc t i = p → cnt (W.st t) K i = 0 := fun {i} h3 h4 => by
    have := T.pot z h3.le (a := 0) (by rw [show (W.st t i).pc = p from h4]; omega) (by
      rw [show (W.st t i).pc = p from h4]; simp only [tab]; rw [show (Nat.ble 0 p && Nat.blt p K) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl)
    simpa [weigh] using this
  exact T.once_eq h hi hj (by rw [show (W.st t i).pc = p from h1]; exact .head _) (by rw [show (W.st t j).pc = p from h2]; exact .head _) ((zero hi h1).trans (zero hj h2).symm)

theorem only_once {p q : Nat} (h : onceOk 485 [p] [(q, 486)] = true) (hp : p < 485) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = p) (h2 : W.pc t j = p) : i = j := once_before z485 (by decide) h hp hi hj h1 h2

/-- So a lane is once at a line of the round. -/
theorem pass_once {H e L h' v : Nat} (hx : (H, e, L, h', v) ∈ passes) {t : Thread k} {i j p : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hp : W.Past t i) (hq : W.Past t j) (h1 : W.pc t i = p) (h2 : W.pc t j = p) (hh : headOf p = H) (hlt : H < p) : i = j := by
  have T := W.way t
  have hl : p < len := h1 ▸ T.pc_lt hi
  obtain ⟨a1, a2, -, -⟩ := T.at_ (q := H) hi.le h1 hl hh.le hlt
  obtain ⟨b1, b2, -, -⟩ := T.at_ (q := H) hj.le h2 hl hh.le hlt
  obtain ⟨-, m, a3, a4⟩ := base_at hx (by omega) (hp.mono (Nat.sub_le ..)) a2
  obtain ⟨-, n, b3, b4⟩ := base_at hx (by omega) (hq.mono (Nat.sub_le ..)) b2
  have he : e < 485 := by
    simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide
  have : m = n := only_once (List.all_eq_true.1 passes_once _ hx) he (by omega) (by omega) a4 b4
  omega

theorem base_kept {H e L h' v : Nat} (hx : (H, e, L, h', v) ∈ passes) {t : Thread k} {i p : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i = p) (hl : p < len) (hh : headOf p = H) (hlt : H < p) : W.ρ t i v = 5 * wp t + 20 * t.1.val := by
  obtain ⟨m, st⟩ := at_head W hi h1 hl hh hlt
  rw [st v (.inl (by simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega))]
  exact (base_at hx (by omega) (hp.mono (Nat.sub_le ..)) m).1

/-- The test before a row's load: a lane of the first thirty, with a row. -/
theorem none_at {H e L h' v : Nat} (hx : (H, e, L, h', v) ∈ passes) {t : Thread k} {i p : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i = p) (hpl : 287 ≤ p ∧ p < 493) (hh : headOf p = H) (hlt : H < p) :
    (noneT v).eval (W.ρ t i) = 0 ↔ ln t < 30 ∧ item t < 6 * k.rows := by
  have h2 := base_kept hx hi hp h1 (by unfold len; omega) hh hlt
  have h3 := W.set.cta t
  have h4 := W.wp_lt t
  have h5 := ln_lt t
  have h6 := W.set.rows_le
  simp only [noneT, sixT, Term.eval, op_mov, op_or, op_ge, op_gt, op_add, op_hi, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), h2, ln_num hi, rows_at' hi hp (by omega), six_num h5]
  have h7 := none_num h4 h3 h5 h6
  have h8 : 29 % 2 ^ 32 < ln t % 2 ^ 32 ↔ 30 ≤ ln t := by omega
  unfold item
  simp only [h7, h8]
  by_cases a : 30 ≤ ln t <;> by_cases b : 6 * k.rows ≤ 120 * t.1.val + 30 * wp t + ln t <;> simp [a, b] <;> omega

/-- **What the load of a row's expert gives.** -/
theorem load_expert (Kn : Experts W) {H e L h' v : Nat} (hx : (H, e, L, h', v) ∈ passes) {t : Thread k} {i q w x : Nat} {a : Src Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = q) (hl : line q = (none, .ld .weak (.sp .global) w [x] a)) (hb : rd (bankAt q) a = some (whoT v)) (hw : w = 4 ∨ w = 8) (hh : headOf q = H) (hlt : H < q) (hq : 287 ≤ q ∧ q < 493) (hr : item t < 6 * k.rows) :
    (W.st t (i + 1)).regs x = some (expertAt k C (item t) % 2 ^ (8 * w)) := by
  have hpi := hp.mono (Nat.le_succ i)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hbs := base_kept hx hi.le hpi hpc (hpc ▸ N.lt) hh hlt
  have hr0 := W.set.rows_le
  obtain ⟨h64, -⟩ := W.set.buf_low W.set.gpu
  have hB := buf_at hi.le hpi (by omega) (by unfold tlen; omega)
  have hi5 := W.set.cta t
  have hva : (W.st t i).val (env k t) a = some (C.buffer k.r k.r + (At.expert + 8 * item t)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = q from hpc]; exact hb), whoT, show (293183232 : Int) = ((293183232 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_mad, op_wide32, hB, hbs, ln_num hi.le]
    have e1 : ((5 * wp t + 20 * t.1.val) * 6 + ln t) % 2 ^ 32 = item t := by unfold item at hr ⊢; omega
    rw [e1]
    generalize C.buffer k.r k.r = B at h64 ⊢
    refine congrArg some ?_
    simp only [At.size, At.expert] at h64 ⊢; omega
  have hby := W.set.bytes_buf t (q := k.r) (o := At.expert + 8 * item t) (w := w) W.set.gpu (by simp only [At.size, At.expert]; omega) (by omega) (by rcases hw with rfl | rfl <;> decide) (by rcases hw with rfl | rfl <;> simp only [At.expert] <;> omega)
  obtain ⟨u, pk, h1, h2⟩ := N.rec_ld1 ((congrArg line hpc).trans hl) hva hby
  obtain ⟨ev, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 0 0 = some _)
  have h3 := Kn hev (by omega) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hr hw (fp_word W.set.gpu hev)
  have h4 : W.H.rv ev = u := by simp [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR]
  rw [h2, ← h4, h3]
  simp only [Val.loaded, Nat.mod_mod]

/-- **What a lane counts**, in the first pass (line 312) or the second (460): the expert of its row's place, once. -/
theorem count_at (Kn : Experts W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 312 ∨ W.pc t i = 460) :
    wp t < 4 ∧ ln t < 30 ∧ item t < 6 * k.rows ∧ expertAt k C (item t) < 384 ∧ ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨cword k t.1 (expertAt k C (item t)), .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩ := by
  obtain ⟨l306, l453, o306, o453, l312, l460⟩ := count_lines
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, ⟨t3, t3'⟩, ⟨t4, t4'⟩, h312, h460, h306, h453, h302, h449, -, -⟩ := count_tests
  obtain ⟨o312, o460⟩ := count_ops
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : W.pc t i < len := N.lt
  have hrole := role hi hp (by omega)
  have hw : wp t < 4 := by
    have : roleAt (W.pc t i) = 255 := by rcases hpc with h | h <;> rw [h] <;> decide +kernel
    rw [this] at hrole
    have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
    have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
    omega
  have hb' := (wp_num hi.le hp (by omega)).2
  have hrk := rk_lt t
  have hrk' : rk t = t.1.val % 2 := rfl
  have fin : ∀ {p x : Nat} {a : Src Nat}, W.pc t i = p → line p = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) x a [.imm 1]) → expertAt k C (item t) < 384 → (W.st t i).val (env k t) a = some (rk t * 2 ^ 24 + 1024 + 4 * expertAt k C (item t)) →
      ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨cword k t.1 (expertAt k C (item t)), .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩ := fun {p x a} h1 h2 h3 h4 => by
    have hby := W.set.bytesOwn t (al := 4) (n := 4) (o := 4 * expertAt k C (item t)) (by unfold smBytes; omega) (by decide) (by omega) (by decide)
    rw [adr_def, ← hrk'] at hby
    obtain ⟨u, -, h5, -⟩ := N.rec_atom (xs := [1]) ((congrArg line h1).trans h2) h4 hby rfl rfl
    exact ⟨u, h5⟩
  rcases hpc with h | h
  · have c1 := T.passed1 (i := i) (p := 312) (q := 302) (r := 199) (u := 313) hi.le h (by decide) (by rw [h312]; decide) (by decide) t1 t1' (by decide)
    obtain ⟨hln, hr⟩ := (none_at (.head _) hi.le hp h (by decide) h312 (by decide)).1 c1
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := 306) (by rw [h312]; decide) (by decide)
    have hx := load_expert Kn (.head _) m1 (hp.mono (by omega)) m3 l306 o306 (.inl rfl) h306 (by decide) (by decide) hr
    have hv : W.ρ t i 2548 = expertAt k C (item t) % 2 ^ 32 := by
      rw [show (2548 : Nat) = ans 306 0 from rfl, m4 0 (by decide), l306]
      change ((W.st t _).regs 203).getD 0 = _
      rw [hx]; rfl
    have c2 := T.passed1 (i := i) (p := 312) (q := 308) (r := 204) (u := 313) hi.le h (by decide) (by rw [h312]; decide) (by decide) t3 t3' (by decide)
    simp only [Term.eval, op_gt, hv] at c2
    have he : expertAt k C (item t) < 384 := few_or_none (W.set.names_one hr) trivial (by by_contra h3; rw [ite_eq_left (by omega)] at c2; cases c2)
    refine ⟨hw, hln, hr, he, fin h l312 he ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 312 from h]; exact o312), show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb', hv]
    exact congrArg some (cell_num hrk he)
  · have c1 := T.passed1 (i := i) (p := 460) (q := 449) (r := 320) (u := 481) hi.le h (by decide) (by rw [h460]; decide) (by decide) t2 t2' (by decide)
    obtain ⟨hln, hr⟩ := (none_at (.tail _ (.head _)) hi.le hp h (by decide) h460 (by decide)).1 c1
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := 453) (by rw [h460]; decide) (by decide)
    have hx := load_expert Kn (.tail _ (.head _)) m1 (hp.mono (by omega)) m3 l453 o453 (.inr rfl) h453 (by decide) (by decide) hr
    have hv : W.ρ t i 3724 = expertAt k C (item t) % 2 ^ 64 := by
      rw [show (3724 : Nat) = ans 453 0 from rfl, m4 0 (by decide), l453]
      change ((W.st t _).regs 324).getD 0 = _
      rw [hx]; rfl
    have c2 := T.passed1 (i := i) (p := 460) (q := 456) (r := 326) (u := 481) hi.le h (by decide) (by rw [h460]; decide) (by decide) t4 t4' (by decide)
    simp only [Term.eval, op_gt, op_cvt, hv] at c2
    have he : expertAt k C (item t) < 384 := few_or_none (W.set.names_one hr) trivial (by by_contra h3; rw [ite_eq_left (by omega)] at c2; cases c2)
    refine ⟨hw, hln, hr, he, fin h l460 he ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 460 from h]; exact o460), show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb', hv]
    exact congrArg some (cell_num' hrk he)
end World
end Lachesis.MegaMoeEightGpus
