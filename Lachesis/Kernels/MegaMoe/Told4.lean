import Kernels.MegaMoe.RowW
import Kernels.MegaMoe.Once

/-! # The two passes over the rows

A lane of warps 0 to 3 has one row to count, the row of its own number among the threads of these warps in all blocks: there are 18,944 of them, and at most 17,280 rows. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The row that a lane of warps 0 to 3 counts. -/
def row (t : Thread k) : Nat := 128 * t.1.val + t.2.val
/-- Expert `e`'s count in block `c`'s shared memory. -/
def cword (c e : Nat) : List Loc := (List.range 4).map fun j => sm c (4 * e + j)
theorem mem_wd {c e c' o : Nat} : sm c' o ∈ cword c e ↔ c' = c ∧ o / 4 = e := by
  unfold cword
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, h1, h2⟩; obtain ⟨rfl, rfl⟩ := sm_inj h2; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨o % 4, by omega, by congr 1; omega⟩

/-- The passes: the head of the loop, the line before it, the line that goes back, the number of the warp's first row. -/
def passes : List (Nat × Nat × Nat × Nat) := [(258, 257, 277, 103072), (313, 312, 339, 104096)]
def baseT : Term := .binary (.add 32) (.binary (.shl 32) (.var 284) (.lit 5)) (.binary (.shl 32) (.var 3) (.lit 7))
def backT (v : Nat) : Term := .binary (.setp .lt 32 false) (.binary (.add 32) (.var v) (.lit 18944)) (.var 2084)
/-- Where a row's expert is. -/
def whoT (v : Nat) : Term := .disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.binary (.add 32) (.var v) (.unary .mov (.var 2))) (.lit 8))) 64 192106752
theorem passes_ok : (passes.all fun (H, e, L, v) => decide (predT H = [e, L]) && (cutOf H).isSome && ((edge e H).any fun (x, u) => Nat.beq x v && u.any fun u => sameT (strip u) baseT && u.avoids (ans e 0) (ans e 8)) &&
    (match line L with | (some (r, true), .bra z) => Nat.beq z H && decide (look (bankAt L) r = some (backT v)) | _ => false) && (List.range len).all fun q => !ownBy q v || Nat.beq q H) = true := by decide +kernel
theorem passes_once : (passes.all fun (H, e, _, _) => onceOk len [e] [(H, len)]) = true := by decide +kernel
theorem d248 : domOk 248 [(249, 348)] = true := by decide +kernel
theorem count_lines : line 265 = (none, .ld .weak (.sp .global) 8 [187] (.disp 186 64 192106752)) ∧ line 320 = (none, .ld .weak (.sp .global) 4 [229] (.disp 228 64 192106752)) ∧ rd (bankAt 265) (.disp 186 64 192106752) = some (whoT 103072) ∧ rd (bankAt 320) (.disp 228 64 192106752) = some (whoT 104096) ∧
    line 273 = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) 194 (.disp 193 32 0) [.imm 1]) ∧ line 326 = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) 234 (.disp 233 32 0) [.imm 1]) := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem count_tests : (line 262 = (some (184, true), .bra 274) ∧ look (bankAt 262) 184 = some (.binary (.or 1) (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 31)) (.binary (.setp .ge 32 false) (.binary (.add 32) (.var 103072) (.unary .mov (.var 2))) (.var 2084)))) ∧
    (line 317 = (some (226, true), .bra 336) ∧ look (bankAt 317) 226 = some (.binary (.or 1) (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 31)) (.binary (.setp .ge 32 false) (.binary (.add 32) (.var 104096) (.unary .mov (.var 2))) (.var 2084)))) ∧
    (line 268 = (some (189, true), .bra 274) ∧ look (bankAt 268) 189 = some (.binary (.setp .ne 64 false) (.binary (.and 64) (.var 2220) (.lit 4294967280)) (.lit 0))) ∧ (line 322 = (some (230, true), .bra 336) ∧ look (bankAt 322) 230 = some (.binary (.setp .gt 32 false) (.var 2660) (.lit 15))) ∧
    headOf 273 = 258 ∧ headOf 326 = 313 ∧ headOf 265 = 258 ∧ headOf 320 = 313 ∧ headOf 262 = 258 ∧ headOf 317 = 313 ∧ headOf 268 = 258 ∧ headOf 322 = 313 := by decide +kernel
theorem count_ops : rd (bankAt 273) (.disp 193 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.unary (.cvt 32 64 false) (.var 2220)) (.lit 2))) 32 0) ∧ rd (bankAt 326) (.disp 233 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.shl 32) (.var 2660) (.lit 2))) 32 0) := by decide +kernel

theorem base_num {w c : Nat} (hw : w < 16) (hc : c < 148) : (w * 2 ^ 5 % 2 ^ 32 + c * 2 ^ 7 % 2 ^ 32) % 2 ^ 32 = 32 * w + 128 * c := by omega

/-! ## Three kinds of lines -/

namespace Nx
variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s')
include N
/-- An atomic update: what it records, and what it gives. -/
theorem rec_atom {sem : Strength (Rd × Wr)} {sp : Win} {w x v : Nat} {o : AtomOp} {a : Src Nat} {srcs : List (Src Nat)} {l : List Loc} {xs : List Nat} (hl : line s.pc = (none, .atom sem sp w o x a srcs)) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : srcs.mapM (s.val e) = some xs) (hn : xs.length = o.arity) :
    ∃ (u : Val) (pk : Nat), r = ⟨[[.acc ⟨l, .rmw sem (.atom o (xs.map (· % 2 ^ (8 * w))) w) (some .ret) u⟩]], []⟩ ∧ s'.regs x = some (u.loaded w pk) := by
  have hn' : (xs.map (· % 2 ^ (8 * w))).length = o.arity := by rw [List.length_map]; exact hn
  have step : ∀ told pick, (Instr.atom sem sp w o x a srcs).step e s told pick = some (⟨[[.acc ⟨l, .rmw sem (.atom o (xs.map (· % 2 ^ (8 * w))) w) (some .ret) (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded w (pick.num 0))).adv) := fun told pick => by
    simp only [Instr.step, ha, hb, hx, hn', guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨told.own 0, pick.num 0, h1.symm, by rw [← h2]; simp [TState.adv, TState.set]⟩
/-- A store of one word. -/
theorem rec_st1 {sem : Strength Wr} {sp : Win} {w v y : Nat} {a x : Src Nat} {l : List Loc} (hl : line s.pc = (none, .st sem sp w a [x])) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : s.val e x = some y) : r = ⟨[[.acc ⟨l, .write sem (y % 2 ^ (8 * w))⟩]], []⟩ := by
  have he : e.elems sp w [x].length v = some [l] := by rw [List.length_singleton, Env.elems_one, hb]; rfl
  have hy : [x].mapM (s.val e) = some [y] := by simp [hx]
  have step : ∀ told pick, (Instr.st sem sp w a [x]).step e s told pick = some (⟨[[.acc ⟨l, .write sem (y % 2 ^ (8 * w))⟩]], []⟩, s.adv) := fun told pick => by
    simp only [Instr.step, ha, he, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm
end Nx

namespace World
theorem tid_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 1 = t.2.val ∧ W.ρ t i 3 = t.1.val := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  constructor <;> rw [h2 _ (by decide)] <;> change ((env k d t).start.regs _).getD 0 = _ <;> rw [W.set.initial t] <;> rfl
theorem wp_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) : W.ρ t i 284 = wp t ∧ W.ρ t i 4 = rk t * 2 ^ 24 := ⟨(fit hi hp h).1.base 284 rfl, (fit hi hp h).1.base 4 rfl⟩
theorem row_def (t : Thread k) : row t = 128 * t.1.val + 32 * wp t + ln t := by unfold row wp ln; omega

/-- The number of rows, as the counting lanes have it. -/
theorem rows_at' {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 249 ≤ W.pc t i ∧ W.pc t i < 348) : W.ρ t i 2084 = rows k := by
  have T := W.way t
  have hl : W.pc t i < len := by unfold len; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d248 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
  have h4 := World.param p248 (i := j) (by omega) (hp j h1) (hp.mono h1.le) h2
  have h5 := T.gave (i := j) (by omega) (k := 0) (r := 173) (by rw [h2]; rfl) (by decide)
  rw [h2, h4] at h5
  have h6 := T.hold_ans (K := 248) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi fun m h7 h8 h9 => by
    have := h3 m (by omega) (by omega)
    rw [h9] at this; cases this
  change W.ρ t i (ans 248 0) = _
  rw [h6, h5]
  have hr := (out_room W).2.2.2
  change rows k / 256 ^ 0 % 256 ^ 4 = rows k
  rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hr (by decide))

/-- **Each pass is one round**, from the warp's own first row. -/
theorem base_at {H e L v : Nat} (hx : (H, e, L, v) ∈ passes) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = H) : W.ρ t i v = 32 * wp t + 128 * t.1.val ∧ ∃ m, i = m + 1 ∧ W.pc t m = e := by
  have T := W.way t
  have h := List.all_eq_true.1 passes_ok _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  have hb : H < len ∧ H ≠ 0 ∧ e + 1 = H ∧ 24 ≤ e ∧ L + 1 ≠ H ∧ 249 ≤ L ∧ L < 348 ∧ v ∈ [103072, 104096] := by
    simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans hpc).symm b2
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := hi
  have hpm := hp.mono (Nat.le_succ m)
  have hpr := came_from W hm hpc b1 h2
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
    simp only [baseT, Term.eval, op_add, op_shl _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), (wp_num hm.le hpm (by omega)).1, (tid_num hm.le).2]
    exact base_num (W.wp_lt t) (W.set.cta t)
  · exfalso
    split at h4
    swap
    · cases h4
    rename_i r z hl
    rw [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h4
    obtain ⟨rfl, h4⟩ := h4
    have hc := (took_br hm h hl h4).1 (by rw [hpc]; omega)
    simp only [backT, Term.eval, op_add, op_lt, rows_at' hm.le hpm (by omega)] at hc
    have hr := (out_room W).2.2.2
    obtain ⟨z, e, -, g, -⟩ := (wide plainF_ok plainR_ok plainG_ok hm.le hpm (plain_given W m hm.le hpm)).1 (v, ⟨0, 0, 18912, 32, 0⟩) (List.mem_append_left _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at b8
      rcases b8 with rfl | rfl <;> simp [plainR]))
    have e : W.ρ t m v = 0 + z := e
    have g : z ≤ 18912 := g
    rw [ite_eq_right (by omega)] at hc
    exact hc rfl

/-- So a lane is once at a line of the round. -/
theorem pass_once {H e L v : Nat} (hx : (H, e, L, v) ∈ passes) {t : Thread k} {i j p : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hp : W.Past t i) (hq : W.Past t j) (h1 : W.pc t i = p) (h2 : W.pc t j = p) (hh : headOf p = H) (hlt : H < p) : i = j := by
  have T := W.way t
  have hl : p < len := h1 ▸ T.pc_lt hi
  obtain ⟨a1, a2, -, -⟩ := T.at_ (q := H) hi.le h1 hl hh.le hlt
  obtain ⟨b1, b2, -, -⟩ := T.at_ (q := H) hj.le h2 hl hh.le hlt
  obtain ⟨-, m, a3, a4⟩ := base_at hx (by omega) (hp.mono (Nat.sub_le ..)) a2
  obtain ⟨-, n, b3, b4⟩ := base_at hx (by omega) (hq.mono (Nat.sub_le ..)) b2
  have zero : ∀ i ≤ (W.runs t).length, cnt (W.st t) len i = 0 := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro h; simp only [cnt, ih (by omega), ite_eq_right (T.pc_lt (show i < (W.runs t).length by omega)).ne]
  have : m = n := T.once_eq (List.all_eq_true.1 passes_once _ hx) (by omega) (by omega) (by rw [show (W.st t m).pc = e from a4]; exact .head _) (by rw [show (W.st t n).pc = e from b4]; exact .head _) ((zero m (by omega)).trans (zero n (by omega)).symm)
  omega

theorem base_kept {H e L v : Nat} (hx : (H, e, L, v) ∈ passes) {t : Thread k} {i p : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : W.pc t i = p) (hl : p < len) (hh : headOf p = H) (hlt : H < p) : W.ρ t i v = 32 * wp t + 128 * t.1.val := by
  obtain ⟨m, st⟩ := at_head W hi h1 hl hh hlt
  rw [st v (.inl (by simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega))]
  exact (base_at hx (by omega) (hp.mono (Nat.sub_le ..)) m).1

/-- **What the load of a row's expert gives.** -/
theorem load_expert {H e L v : Nat} (hx : (H, e, L, v) ∈ passes) {t : Thread k} {i q w x : Nat} {a : Src Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = q) (hl : line q = (none, .ld .weak (.sp .global) w [x] a)) (hb : rd (bankAt q) a = some (whoT v)) (hw : w = 4 ∨ w = 8) (hh : headOf q = H) (hlt : H < q) (hr : row t < rows k) :
    (W.st t (i + 1)).regs x = some (C.expert (row t) % 2 ^ (8 * w)) := by
  have hpi := hp.mono (Nat.le_succ i)
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hbs := base_kept hx hi.le hpi hpc (hpc ▸ N.lt) hh hlt
  have h118 : 118 ≤ W.pc t i := by simp only [passes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  have hr0 := (out_room W).2.2.2
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hva : (W.st t i).val (env k d t) a = some (bufA k + 192106752 + 8 * row t) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = q from hpc]; exact hb), whoT, show (192106752 : Int) = ((192106752 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, buf hi.le hpi h118 N.lt, hbs, ln_num hi.le]
    have e1 : (32 * wp t + 128 * t.1.val + ln t) % 2 ^ 32 = row t := by rw [row_def] at hr ⊢; omega
    rw [e1]; exact congrArg some (exp_num h64 (by omega))
  have hroom : bufA k ≤ bufA k + 192106752 + 8 * row t ∧ bufA k + 192106752 + 8 * row t + w ≤ bufA k + 192314112 ∧ (bufA k + 192106752 + 8 * row t) % w = 0 ∧ 0 < w ∧ w ≤ 8 := by rcases hw with rfl | rfl <;> omega
  obtain ⟨ev, n, h1, h2⟩ := ld_head hi hp ((congrArg line hpc).trans hl) hva hroom.1 hroom.2.1 hroom.2.2.1 hroom.2.2.2.1
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have := expert_word W hr hroom.2.2.2.2 f1 f2 f3
  rw [h2]
  have e2 : 2 ^ (8 * w) = 256 ^ w := by rw [Nat.pow_mul]
  rw [e2, this]

/-- A row that a lane of the passes goes on with. -/
theorem lane_in {r l R : Nat} (h : AluOp.apply (.or 1) [if 31 % 2 ^ 32 < l % 2 ^ 32 then 1 else 0, if R % 2 ^ 32 ≤ r % 2 ^ 32 then 1 else 0] = 0) (hr : r < 2 ^ 32) (hR : R < 2 ^ 32) : r < R := by
  rw [op_or] at h
  by_contra hc
  rw [ite_eq_left (show R % 2 ^ 32 ≤ r % 2 ^ 32 by omega)] at h
  split at h <;> cases h

/-- **What a lane counts**, in the first pass (line 273) or the second (326): its row's expert, once. -/
theorem count_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 273 ∨ W.pc t i = 326) :
    wp t < 4 ∧ row t < rows k ∧ C.expert (row t) < 16 ∧ ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨cword t.1 (C.expert (row t)), .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩ := by
  obtain ⟨l265, l320, o265, o320, l273, l326⟩ := count_lines
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩, ⟨t3, t3'⟩, ⟨t4, t4'⟩, h273, h326, h265, h320, h262, h317, -, -⟩ := count_tests
  obtain ⟨o273, o326⟩ := count_ops
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : W.pc t i < len := N.lt
  have hR := (out_room W).2.2.2
  have hrole := role hi hp (by omega)
  have hw : wp t < 4 := by
    have : roleAt (W.pc t i) = 255 := by rcases hpc with h | h <;> rw [h] <;> decide +kernel
    rw [this] at hrole
    have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
    have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
    omega
  have hrow : row t < 2 ^ 32 := by have := W.set.cta t; have := ln_lt t; rw [row_def]; omega
  have hE := fun h => (W.set.host.experts (row t) h).1
  have hb' := (wp_num hi.le hp (by omega)).2
  have hrk := rk_lt t
  have hrk' : rk t = t.1.val % 2 := rfl
  have fin : ∀ {p x : Nat} {a : Src Nat}, W.pc t i = p → line p = (none, .atom (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 4 (.alu (.add 32)) x a [.imm 1]) → C.expert (row t) < 16 → (W.st t i).val (env k d t) a = some (rk t * 2 ^ 24 + 1024 + 4 * C.expert (row t)) →
      ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨cword t.1 (C.expert (row t)), .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩ := fun {p x a} h1 h2 h3 h4 => by
    have hby := W.set.bytesOwn t (al := 4) (n := 4) (o := 4 * C.expert (row t)) (by unfold smBytes; omega) (by decide) (by omega) (by decide)
    rw [adr_def, ← hrk'] at hby
    obtain ⟨u, -, h5, -⟩ := N.rec_atom (xs := [1]) ((congrArg line h1).trans h2) h4 hby rfl rfl
    exact ⟨u, h5⟩
  rcases hpc with h | h
  · have hbs := base_kept (.head _) hi.le hp h (by decide) h273 (by decide)
    have c1 := T.passed1 (i := i) (p := 273) (q := 262) (r := 184) (u := 274) hi.le h (by decide) (by rw [h273]; decide) (by decide) t1 t1' (by decide)
    simp only [Term.eval, op_gt, op_ge, op_add, op_mov, hbs, ln_num hi.le, rows_at' hi.le hp (by omega)] at c1
    have hr : row t < rows k := lane_in (l := ln t) (r := row t) (by rw [row_def] at hrow ⊢; rw [← c1]; congr 6; omega) hrow (by omega)
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := 265) (by rw [h273]; decide) (by decide)
    have hx := load_expert (.head _) m1 (hp.mono (by omega)) m3 l265 o265 (.inr rfl) h265 (by decide) hr
    have hv : W.ρ t i 2220 = C.expert (row t) % 2 ^ 64 := by
      rw [show (2220 : Nat) = ans 265 0 from rfl, m4 0 (by decide), l265]
      change ((W.st t _).regs 187).getD 0 = _
      rw [hx]; rfl
    have c2 := T.passed1 (i := i) (p := 273) (q := 268) (r := 189) (u := 274) hi.le h (by decide) (by rw [h273]; decide) (by decide) t3 t3' (by decide)
    have h16 : W.ρ t i 2220 % 2 ^ 32 < 16 := low4 (by
      simp only [Term.eval, op_ne, op_and, Nat.mod_mod] at c2
      by_contra h3
      rw [ite_eq_left (by simpa using h3)] at c2; cases c2)
    have he : C.expert (row t) < 16 := (hE hr).resolve_right fun h0 => by rw [hv, h0] at h16; revert h16; decide
    refine ⟨hw, hr, he, fin h l273 he ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 273 from h]; exact o273), show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_cvt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb', hv]
    exact congrArg some (by omega)
  · have hbs := base_kept (.tail _ (.head _)) hi.le hp h (by decide) h326 (by decide)
    have c1 := T.passed1 (i := i) (p := 326) (q := 317) (r := 226) (u := 336) hi.le h (by decide) (by rw [h326]; decide) (by decide) t2 t2' (by decide)
    simp only [Term.eval, op_gt, op_ge, op_add, op_mov, hbs, ln_num hi.le, rows_at' hi.le hp (by omega)] at c1
    have hr : row t < rows k := lane_in (l := ln t) (r := row t) (by rw [row_def] at hrow ⊢; rw [← c1]; congr 6; omega) hrow (by omega)
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := 320) (by rw [h326]; decide) (by decide)
    have hx := load_expert (.tail _ (.head _)) m1 (hp.mono (by omega)) m3 l320 o320 (.inl rfl) h320 (by decide) hr
    have hv : W.ρ t i 2660 = C.expert (row t) % 2 ^ 32 := by
      rw [show (2660 : Nat) = ans 320 0 from rfl, m4 0 (by decide), l320]
      change ((W.st t _).regs 229).getD 0 = _
      rw [hx]; rfl
    have c2 := T.passed1 (i := i) (p := 326) (q := 322) (r := 230) (u := 336) hi.le h (by decide) (by rw [h326]; decide) (by decide) t4 t4' (by decide)
    have h16 : W.ρ t i 2660 % 2 ^ 32 < 16 := by
      simp only [Term.eval, op_gt] at c2
      by_contra h3
      rw [ite_eq_left (by omega)] at c2; cases c2
    have he : C.expert (row t) < 16 := (hE hr).resolve_right fun h0 => by rw [hv, h0] at h16; revert h16; decide
    refine ⟨hw, hr, he, fin h l326 he ?_⟩
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 326 from h]; exact o326), show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), hb', hv]
    exact congrArg some (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.count_at
